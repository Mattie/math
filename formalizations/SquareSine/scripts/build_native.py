#!/usr/bin/env python3
"""Build the SquareSine Lean modules with a fixed number of Lean processes."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import re
import subprocess
from pathlib import Path


IMPORT = re.compile(r"^(?:(?:public|private|meta) )*import ([\w.]+)", re.MULTILINE)
LIBRARY = Path(".lake/build/lib/lean")


def module_path(module, extension):
    return Path(*module.split(".")).with_suffix(extension)


def add_module(graph, module):
    source = module_path(module, ".lean")
    if module in graph or not source.is_file():
        return
    imports = IMPORT.findall(source.read_text(encoding="utf-8"))
    graph[module] = {name for name in imports if module_path(name, ".lean").is_file()}
    for imported in graph[module]:
        add_module(graph, imported)


def compile_module(module, dependencies):
    source = module_path(module, ".lean")
    artifact = LIBRARY / module_path(module, ".olean")
    input_time = max(
        [source.stat().st_mtime_ns]
        + [(LIBRARY / module_path(name, ".olean")).stat().st_mtime_ns for name in dependencies]
    )
    if artifact.exists() and artifact.stat().st_mtime_ns >= input_time:
        return False

    artifact.parent.mkdir(parents=True, exist_ok=True)
    pending = artifact.with_suffix(".pending.olean")
    options = [] if module == "PinProofs" else ["-DautoImplicit=false"]
    try:
        result = subprocess.run(
            ["lean", "-j1", *options, "-o", str(pending), str(source)],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8", errors="replace",
        )
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        pending.replace(artifact)
    finally:
        pending.unlink(missing_ok=True)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3, help="maximum simultaneous Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not Path("SquareSine.lean").is_file() or not Path("OAI").is_dir():
        parser.error("Run from the SquareSine project directory after preparing OAI sources")

    graph = {}
    add_module(graph, "SquareSine")
    schedule = TopologicalSorter(graph)
    schedule.prepare()
    ready = []
    active = {}
    completed = compiled = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        while schedule.is_active():
            ready.extend(sorted(schedule.get_ready(), reverse=True))
            while ready and len(active) < args.jobs:
                module = ready.pop()
                active[workers.submit(compile_module, module, graph[module])] = module
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                module = active.pop(future)
                rebuilt = future.result()
                schedule.done(module)
                completed += 1
                compiled += int(rebuilt)
                if rebuilt:
                    print(f"[{completed}/{len(graph)}] Built {module}", flush=True)
    print(f"Verified build of {completed} Lean modules ({compiled} compiled in this invocation)")


if __name__ == "__main__":
    main()
