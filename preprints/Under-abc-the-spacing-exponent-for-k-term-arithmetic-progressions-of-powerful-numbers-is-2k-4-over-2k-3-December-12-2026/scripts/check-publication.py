"""Check publication integrity and recorded local results without running Lean."""
import hashlib
import json
from pathlib import Path
import re

PAPER = Path(__file__).resolve().parents[1]
LEAN = PAPER.parents[1] / "formalizations" / "PowerfulProgressions"
EVIDENCE = LEAN / "evidence"
TARGETS = [
    "PowerfulProgressions." + name for name in (
        "radical_block", "weighted_spacing", "spacing_lower", "spacing_upper",
        "spacing_exact", "marked_of_abc", "lower_of_abc", "spacing_of_abc",
    )
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, detail):
    if not ok:
        raise SystemExit(f"Publication check failed: {detail}")


def read(file):
    return file.read_text(encoding="utf-8")


def main():
    expected = json.loads(read(PAPER / "package-manifest.json"))
    for group, root in (("preprint", PAPER), ("lean", LEAN)):
        for name, digest in expected[group].items():
            path = root / name
            check(path.resolve().is_relative_to(root), name)
            check(hashlib.sha256(path.read_bytes()).hexdigest() == digest, name)

    inputs = {}
    for line in read(EVIDENCE / "inputs.sha256").splitlines():
        digest, name = line.split()
        inputs[name] = digest
        check(expected["lean"].get(name) == digest, name)
    check(set(inputs) == {"Solution.lean", "Challenge.lean", "Audit.lean", "lakefile.toml",
                          "lean-toolchain", "lake-manifest.json", "comparator.json", "verify.sh"},
          "build inputs")
    cfg = json.loads(read(LEAN / "comparator.json"))
    check(cfg["theorem_names"] == TARGETS, "comparison targets")
    check(set(cfg["permitted_axioms"]) == ALLOWED, "permitted axioms")
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",
                         read(EVIDENCE / "axioms.log"))
    check(sorted(name for name, _ in reports) == sorted(TARGETS), "axiom coverage")
    for name, axioms in reports:
        check(set(map(str.strip, axioms.split(","))) <= ALLOWED, name)
    check("Build completed successfully" in read(EVIDENCE / "lake.log"), "build")
    result = read(EVIDENCE / "comparator.log").splitlines()
    for kernel in ("Lean default", "nanoda"):
        check(f"{kernel} kernel accepts the solution" in result, kernel)
    control = read(EVIDENCE / "control.log").splitlines()
    check(control == [
        "error: Challenge and solution theorem statement do not match: 'PowerfulProgressions.spacing_of_abc'",
        "exit=1",
    ], "negative control")
    print("Publication hashes and local evidence for eight Lean targets match.")


if __name__ == "__main__":
    main()
