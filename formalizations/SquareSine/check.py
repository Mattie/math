"""Check the SquareSine source and receipt hashes from a repository checkout."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys


PROJECT = Path(__file__).resolve().parent
REPO = PROJECT.parents[1]
UPSTREAM = (
    REPO / "preprints"
    / "The-irrationality-exponent-of-positive-rational-logarithms-is-2-October-7-2026"
    / "lean"
)
VERIFIER = REPO / "verification/isolated-square-sine"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def manifest(path):
    entries = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        require(name not in entries, f"Duplicate entry {name} in {path.name}")
        entries[name] = digest
    return entries


def check_hash(path, expected):
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    require(actual == expected, f"Digest mismatch: {path.relative_to(REPO)}")


def check_hashes(directory, entries):
    for name, digest in entries.items():
        check_hash(directory / name, digest)


def main():
    evidence = PROJECT / "evidence"
    build = json.loads((evidence / "native-build.json").read_bytes())
    require(build["status"] == "passed" and all(step["exit"] == 0 for step in build["commands"]),
            "Native build did not pass")
    require(build["lean"]["commit"] == LEAN and build["pins"]["mathlib"] == MATHLIB,
            "Wrong native build pins")
    check_hash(evidence / "native-source.sha256", build["pins"]["native_source_manifest_sha256"])
    check_hash(PROJECT / "lake-manifest.json", build["pins"]["lake_manifest_sha256"])
    check_hash(PROJECT / "backport/oai-backport.sha256", build["pins"]["generated_oai_manifest_sha256"])
    for name in ("SquareSine.limit", "MO83550.PinnedEndpoint.h1"):
        require(set(build["checked_axioms"][name]) == AXIOMS, f"Unexpected axioms for {name}")
    native = manifest(evidence / "native-source.sha256")
    upstream = manifest(PROJECT / "backport/oai-upstream.sha256")
    port = manifest(PROJECT / "backport/oai-backport.sha256")
    require(len(upstream) == 829 and upstream.keys() == port.keys(), "Wrong backport inventory")
    check_hashes(PROJECT, native)
    check_hashes(UPSTREAM, upstream)

    receipt = json.loads((VERIFIER / "evidence/receipt.json").read_bytes())
    require(receipt["status"] == "passed" and receipt["pins"]["lean"] == LEAN
            and receipt["pins"]["mathlib"] == MATHLIB, "Wrong independent replay result or pins")
    export = receipt["solution_export"]
    require(export["theorem"] == "SquareSine.limit" and export["post_replay_digest_matched"]
            and set(export["axioms"]) == AXIOMS, "Wrong theorem export")
    require(receipt["source_path"] == "formalizations/SquareSine/SquareSine.lean"
            and receipt["source_sha256"] == native["SquareSine.lean"]
            and receipt["compiled_module_sha256"] == build["artifacts_sha256"]["SquareSine.olean"],
            "Independent replay and native build identify different proofs")
    check_hashes(VERIFIER, receipt["verifier_sources_sha256"])
    accepted = {
        "solution-SquareSine-build", "leanchecker", "lean-version", "source-axioms",
        "lean-body-positive", "lean-body-negative-parses", "nanoda-body-positive",
        "standalone-lean", "standalone-nanoda", "comparator",
    }
    rejected = {"lean-body-negative", "nanoda-body-negative", "comparator-mismatch", "comparator-admission"}
    checks = receipt["checks"]
    require(checks.keys() == accepted | rejected, "Wrong independent check inventory")
    for name, result in checks.items():
        require(result["exit"] == 0 if name in accepted else result["exit"] > 0,
                f"Unexpected exit status: {name}")
        check_hash(VERIFIER / "evidence" / f"{name}.log", result["log_sha256"])

    print(f"Matched {len(native)} native inputs, {len(upstream)} upstream sources and {len(checks)} replay logs.",
          flush=True)
    subprocess.run([sys.executable, "-I", PROJECT / "site/check.py"], check=True)


if __name__ == "__main__":
    main()
