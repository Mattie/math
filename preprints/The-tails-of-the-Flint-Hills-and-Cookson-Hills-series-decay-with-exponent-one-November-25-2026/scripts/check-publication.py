#!/usr/bin/env python3
"""Check the published manuscript, its links, and the frozen Lean inputs."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


PAPER = Path(__file__).resolve().parents[1]
REPO = PAPER.parents[1]
FILES = (
    "CITATION.cff",
    "README.md",
    "VERIFY.md",
    "build/main.tex",
    "paper.pdf",
    "scripts/check-publication.py",
)


def main():
    """Validate the publication without regenerating the PDF or running Lean."""
    manifest = json.loads((PAPER / "package-manifest.json").read_text(encoding="utf-8"))
    files = manifest["files"]
    if set(files) != set(FILES):
        raise ValueError("Unexpected publication inventory")
    for name in FILES:
        path = PAPER / name
        if path.is_symlink() or not path.resolve().is_relative_to(PAPER):
            raise ValueError(f"Publication path escapes its package: {name}")
        data = path.read_bytes()
        expected = files[name]
        if len(data) != expected["bytes"] or hashlib.sha256(data).hexdigest() != expected["sha256"]:
            raise ValueError(f"Publication file changed: {name}")
        if path.suffix == ".md":
            for target in re.findall(r"\]\(([^\s)]+)\)", data.decode("utf-8")):
                if "://" in target or target.startswith("#"):
                    continue
                destination = (path.parent / target.split("#", 1)[0]).resolve()
                if not destination.is_relative_to(REPO) or not destination.exists():
                    raise ValueError(f"Missing local link in {name}: {target}")
    if not (PAPER / "paper.pdf").read_bytes().startswith(b"%PDF-"):
        raise ValueError("Invalid PDF header")
    verifier = REPO / "verification/isolated-flint-cookson-tails/verify.py"
    subprocess.run([sys.executable, "-I", "-B", str(verifier)], check=True)
    print(f"Publication integrity passed: {len(files)} files and frozen proof inputs.")


if __name__ == "__main__":
    if not sys.flags.isolated:
        raise SystemExit("Run with Python isolated mode: python3 -I scripts/check-publication.py")
    main()
