"""Stage and verify the three Flint–Cookson tail statements in a clean candidate."""

import argparse
import json
from pathlib import Path
import runpy
import shutil
import sys
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKAGE = ROOT / "formalizations/FlintCooksonHills"
OAI = (PACKAGE / "../../preprints/The-irrationality-exponent-of-positive-rational-logarithms-is-2-October-7-2026/lean").resolve()
MANIFEST = HERE / "source-sha256.json"
SPEC = ("Challenge.lean", "Solution.lean", "config.json")
MODULES = ("TailBasic", "TailExponent", "TailLower", "TailTransfer", "TailUpper", "Tail")
NANODA = "0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929"
NANODA_REC_FIELD_FIX = "8199c74c8166dc1fff1be3b4bd144cb725268628"
TARGETS = [
    "SmallDivisors.sine_hasTwoSidedTail_of_irrationalityExponent_eq_two",
    "SmallDivisors.flint_hills_tail",
    "SmallDivisors.cookson_hills_tail",
]

hills = runpy.run_path(str(ROOT / "verification/isolated-hills/verify.py"))
legacy = hills["legacy"]
require, digest = legacy.require, legacy.digest


def frozen_inputs():
    """Check every input to the reviewed bootstrap and the new candidate."""
    pins, _, _ = legacy.check_inputs()
    config = json.loads((HERE / "config.json").read_text(encoding="utf-8"))
    require(config == {
        "challenge_module": "Challenge", "solution_module": "Solution",
        "theorem_names": TARGETS, "permitted_axioms": legacy.preflight.AXIOMS,
        "enable_nanoda": True,
    }, "Unexpected comparison target or axiom policy")
    inherited = json.loads((PACKAGE / "inherited-sources.json").read_text(encoding="utf-8"))
    require(set(inherited) == {p.relative_to(OAI).as_posix() for p in (OAI / "OAI").rglob("*.lean")},
            "Unexpected inherited OAI source inventory")
    files = {name: OAI / name for name in inherited}
    for name, expected in inherited.items():
        require(digest(legacy.regular(OAI, name)) == expected, f"Inherited OAI source changed: {name}")
    for module in MODULES:
        name = f"SmallDivisors/{module}.lean"
        files[name] = PACKAGE / name
    files.update({name: HERE / name for name in SPEC})
    require(digest(PACKAGE / "lean-toolchain") == digest(legacy.SOURCE / "lean-toolchain"),
            "Lean toolchain pin differs")
    dependency_locks = [json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
                        for root in (PACKAGE, legacy.SOURCE)]
    require({k: v for k, v in dependency_locks[0].items() if k != "name"} ==
            {k: v for k, v in dependency_locks[1].items() if k != "name"}, "Dependency lock differs")
    for name in ("lean-toolchain", "lake-manifest.json"):
        files[name] = PACKAGE / name
    return pins, files, {name: digest(path) for name, path in files.items()}


def stage(path, pins, files, frozen):
    """Copy only frozen source and use generated Lake configuration."""
    legacy.project(path, PACKAGE, pins["mathlib"], ["OAI", "SmallDivisors", "Challenge", "Solution"])
    for name, source in files.items():
        target = path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        require(digest(target) == frozen[name], f"Staged source mismatch: {name}")
    return {**frozen, "lakefile.lean": digest(path / "lakefile.lean")}


def run_hosted(work, pins, files, frozen):
    run = legacy.Preflight(legacy.fresh_work(work))
    run.receipt.update(scope="Fresh isolated Flint–Cookson tail source", targets=TARGETS,
                       source_manifest_sha256=digest(MANIFEST))
    try:
        run.env["LEAN_NUM_THREADS"] = "4"
        legacy.shared.check_capacity(run, "setup", legacy.shared.SETUP_GIB)
        run.setup()
        nanoda = run.checkout("nanoda-tail", "https://github.com/ammkrn/nanoda_lib", NANODA)
        run.command("nanoda-soundness-fix-ancestry",
                    ["git", "merge-base", "--is-ancestor", NANODA_REC_FIELD_FIX, NANODA], cwd=nanoda)
        run.command("build-nanoda-tail",
                    ["rustup", "run", pins["rust"], "cargo", "build", "--release", "--locked"], cwd=nanoda)
        checker = nanoda / "target/release/nanoda_bin"
        run.env["COMPARATOR_NANODA"] = str(checker)
        run.receipt["binaries"]["COMPARATOR_NANODA"] = {"path": str(checker), "sha256": digest(checker)}
        run.receipt["pins"]["nanoda"] = NANODA
        for fixture in ("valid", "mismatch", "axiom"):
            run.fixture(fixture)
        legacy.imported_admission(run)
        packages, dependency_identity = legacy.prepare_dependencies(run, pins)
        path = run.work / "tail-proof"
        protected = stage(path, pins, files, frozen)
        (path / ".lake").mkdir()
        (path / ".lake/packages").symlink_to(packages, target_is_directory=True)
        legacy.save_json(run.evidence / "candidate-inputs.json", protected)
        shutil.copyfile(MANIFEST, run.evidence / "source-sha256.json")
        legacy.shared.check_capacity(run, "proof", legacy.shared.PROOF_GIB)
        code, output = run.command("flint-cookson-tail-comparison", legacy.proof_command(run, path),
                                   cwd=path, allow_failure=True, timeout=legacy.RUNTIME + 60)
        legacy.check_proof_output(code, output, TARGETS)
        require(all(digest(legacy.regular(path, name)) == sha for name, sha in protected.items()),
                "Protected candidate inputs changed")
        require(legacy.tree_identity(packages) == dependency_identity, "Protected dependencies changed")
        require(frozen_inputs()[2] == frozen, "Frozen source changed during the run")
        run.receipt["checks"].update(comparison="passed", protected_inputs="passed")
        run.receipt["status"] = "passed"
    except Exception as error:
        run.receipt.update(status="failed", error=f"{type(error).__name__}: {error}")
        print(run.receipt["error"], file=sys.stderr)
    finally:
        run.receipt["finished_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        run.flush()
    return 0 if run.receipt["status"] == "passed" else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--freeze", action="store_true")
    mode.add_argument("--stage", metavar="DIRECTORY", type=Path)
    mode.add_argument("--run", metavar="WORK_DIRECTORY", type=Path)
    args = parser.parse_args()
    pins, files, frozen = frozen_inputs()
    if args.freeze:
        with MANIFEST.open("x", encoding="utf-8") as stream:
            json.dump(frozen, stream, indent=2)
            stream.write("\n")
        return 0
    require(json.loads(MANIFEST.read_text(encoding="utf-8")) == frozen, "Frozen source mismatch")
    if args.run is not None:
        return run_hosted(args.run, pins, files, frozen)
    if args.stage is not None:
        stage(args.stage, pins, files, frozen)
    print(f"Checked {len(frozen)} frozen files for three comparison targets.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
