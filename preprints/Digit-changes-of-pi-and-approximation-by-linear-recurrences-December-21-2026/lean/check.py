"""Recompile the supplement in the pinned baseline's Lake environment, from source only."""
from __future__ import annotations
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile
from graphlib import TopologicalSorter

root = Path(__file__).resolve().parent
proof = root / "proof"
spec = json.loads((root / "sources.json").read_text(encoding="utf-8"))
names = ("PiHeadline.digit_counts", "PiHeadline.rational_count")
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def verify_files():
    for relative, expected in spec["sources"].items():
        if digest(root / relative) != expected:
            raise SystemExit("Different source bytes in " + relative)
    if {p.stem for p in proof.glob("*.lean")} != set(spec["modules"]):
        raise SystemExit("The module list changed")

def check(jobs):
    verify_files()
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not re.search(r'\bversion 4\.34\.1\b', version):
        raise SystemExit("Expected Lean 4.34.1, got " + version)
    print(version.strip(), flush=True)
    env = os.environ.copy()
    if not env.get("LEAN_PATH"):
        raise SystemExit("Run in the baseline Lake environment as described in README.md")
    env["LEAN_NUM_THREADS"] = "2"
    with tempfile.TemporaryDirectory(prefix="pi-headlines-") as temp:
        env["LEAN_PATH"] = temp + os.pathsep + env["LEAN_PATH"]
        def compile_module(name):
            path = proof / (name + ".lean")
            command = ["lean", "-j2", "-DautoImplicit=false", "-DwarningAsError=true",
                       "-R", str(proof), "-o", str(Path(temp) / (name + ".olean")), str(path)]
            p = subprocess.run(command, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            output = p.stdout.decode("utf-8", errors="replace")
            if p.returncode or "sorryAx" in output:
                raise SystemExit(name + " failed\n" + output)
            if name == "PiHeadline":
                print(output, flush=True)
                for target in names:
                    expected = "'" + target + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    if expected not in output.splitlines():
                        raise SystemExit("Missing expected axiom report for " + target)
            return name
        ready = TopologicalSorter(spec["modules"])
        ready.prepare()
        done = 0
        with ThreadPoolExecutor(max_workers=jobs) as runner:
            pending = set()
            while ready.is_active():
                pending.update(runner.submit(compile_module, name) for name in ready.get_ready())
                finished, pending = wait(pending, return_when=FIRST_COMPLETED)
                for task in finished:
                    name = task.result()
                    ready.done(name)
                    done += 1
                    print(f"[{done}/{len(spec['modules'])}] {name}", flush=True)
        if done != len(spec["modules"]):
            raise SystemExit("Incomplete module traversal")
    verify_files()
    print("All extension sources compiled and both axiom checks passed.")

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--jobs", type=int, default=2)
    args = p.parse_args()
    if args.jobs < 1:
        p.error("--jobs must be positive")
    check(args.jobs)
