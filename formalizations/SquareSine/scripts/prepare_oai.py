#!/usr/bin/env python3
"""Materialize the pinned OAI source closure for this Lean 4.33.1 project."""

import argparse
import hashlib
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


PROJECT = Path(__file__).resolve().parents[1]
REPOSITORY = PROJECT.parents[1]
UPSTREAM = (
    REPOSITORY
    / "preprints"
    / "The-irrationality-exponent-of-positive-rational-logarithms-is-2-October-7-2026"
    / "lean"
)
BACKPORT = PROJECT / "backport"


def inventory(name):
    hashes = {}
    for line in (BACKPORT / name).read_text(encoding="utf-8").splitlines():
        digest, relative_path = line.split("  ", 1)
        path = Path(relative_path)
        if not path.parts or path.parts[0] != "OAI" or ".." in path.parts or path in hashes:
            raise ValueError(f"Invalid inventory path: {relative_path}")
        hashes[path] = digest
    return hashes


def check_hashes(directory, hashes):
    for path, expected in hashes.items():
        actual = hashlib.sha256((directory / path).read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"SHA-256 mismatch for {path.as_posix()}")


def check_backport(directory, hashes):
    actual = {path.relative_to(directory) for path in (directory / "OAI").rglob("*.lean")}
    if actual != hashes.keys():
        raise ValueError("Generated OAI source inventory differs from the lockfile")
    check_hashes(directory, hashes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the generated tree")
    args = parser.parse_args()

    upstream = inventory("oai-upstream.sha256")
    backport = inventory("oai-backport.sha256")
    if not upstream or upstream.keys() != backport.keys():
        raise ValueError("Upstream and backport source inventories must cover the same Lean files")

    check_hashes(UPSTREAM, upstream)
    output = PROJECT / "OAI"
    if output.exists() or args.check:
        check_backport(PROJECT, backport)
    else:
        with tempfile.TemporaryDirectory(prefix=".backport-", dir=PROJECT) as temporary:
            stage = Path(temporary)
            for path in upstream:
                copy = stage / path
                copy.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(UPSTREAM / path, copy)
            shutil.copyfile(UPSTREAM / "OAI" / "LICENSE", stage / "OAI" / "LICENSE")
            subprocess.run(
                [
                    "git", "-c", "core.autocrlf=false", "apply", "--no-index",
                    "--whitespace=nowarn", str(BACKPORT / "oai-lean-4.33.1.patch"),
                ],
                cwd=stage,
                env={**os.environ, "GIT_CEILING_DIRECTORIES": str(PROJECT)},
                check=True,
            )
            check_backport(stage, backport)
            (stage / "OAI").rename(output)
    print(f"Verified {len(backport)} pinned OAI sources for Lean 4.33.1")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
