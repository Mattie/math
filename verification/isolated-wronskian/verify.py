"""Freeze and stage WronskianZeros for clean Lean and Nanoda source verification."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKAGE = ROOT / "formalizations/WronskianZeros"
PAPER = ROOT / "preprints/A-sharp-log-log-m-error-term-for-counting-p-adic-Wronskian-zeros-December-14-2026"
MANIFEST = HERE / "source-sha256.json"
PINS = HERE / "pins.json"
TARGETS = ["paper_first", "paper_second"]
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
SPEC = ("Challenge.lean", "Solution.lean", "config.json")
LOCKS = ("lake-manifest.json", "lean-toolchain")
PAPER_FILES = ("CITATION.cff", "README.md", "VERIFY.md", "build/main.tex", "check.py", "paper.pdf")
HELPERS = (
    "verification/isolated-preflight/preflight.py",
    "verification/isolated-preflight/boundary_probe.c",
    "verification/isolated-6942/verify.py",
    "verification/publication/prepare-independent-runner.sh",
)
WORKFLOW = ".github/workflows/isolated-wronskian.yml"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    require(path.is_file() and not any(part.is_symlink() for part in (path, *path.parents)),
            f"Expected regular file: {path}")
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def inventory():
    pins = read_json(PINS)
    require(read_json(HERE / "config.json") == {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": TARGETS,
        "permitted_axioms": AXIOMS,
        "enable_nanoda": True,
    }, "Unexpected theorem inventory or verification policy")
    require((PACKAGE / "lean/lean-toolchain").read_text().strip()
            == "leanprover/lean4:v" + pins["lean_version"], "Lean toolchain mismatch")
    lock = read_json(PACKAGE / "lean/lake-manifest.json")
    require(lock["name"] == "Multiplicity" and
            [d["rev"] for d in lock["packages"] if d["name"] == "mathlib"] == [pins["mathlib"]],
            "Mathlib lock mismatch")
    entries = [line.split("  ", 1) for line in (PACKAGE / "SHA256SUMS").read_text().splitlines()]
    files = [PACKAGE / name for _, name in entries]
    require(len(files) == 131 and len(set(files)) == len(files), "Unexpected companion inventory")
    for f, (expected, _) in zip(files, entries):
        require(f.is_relative_to(PACKAGE) and ".." not in f.parts, "Unexpected path")
        require(digest(f) == expected, f"Source archive mismatch: {f}")
    require({f for f in files if f.suffix == ".lean"} == set(PACKAGE.glob("*.lean")) | set((PACKAGE / "lean").glob("*.lean")),
            "Unexpected proof modules")
    files.extend([PACKAGE / "SHA256SUMS", PACKAGE / ".gitignore", PACKAGE / "VERIFY.md"])
    files.extend((PACKAGE / "evidence").glob("*"))
    require((HERE / "Solution.lean").read_text(encoding="utf-8").strip() ==
            (PACKAGE / "Audit.lean").read_text(encoding="utf-8").split("#")[0].strip(), "Wrapper mismatch")
    files.extend(PAPER / name for name in PAPER_FILES)
    files.extend(HERE / name for name in (*SPEC, "CompareLocal.lean", "pins.json", "verify.py", "test_verify.py",
                                          "README.md"))
    files.extend(ROOT / name for name in (*HELPERS, WORKFLOW))
    return {path.relative_to(ROOT).as_posix(): digest(path) for path in sorted(files)}


def check_inputs():
    frozen = read_json(MANIFEST)
    current = inventory()
    changed = sorted(name for name in frozen.keys() | current.keys()
                     if frozen.get(name) != current.get(name))
    require(not changed, "Frozen files changed: " + ", ".join(changed))
    return frozen


def stage(path, frozen, *, candidate):
    """Create a trusted bootstrap or a separate source-only candidate."""
    path.mkdir()
    package_relative = PACKAGE.relative_to(ROOT).as_posix() + "/"
    files = {name: PACKAGE / "lean" / name for name in LOCKS}
    if candidate:
        for name in frozen:
            if name.startswith(package_relative + "lean/") and name.endswith(".lean"):
                files[Path(name).name] = ROOT / name
        files["Paper.lean"] = PACKAGE / "Paper.lean"
    files.update({name: HERE / name for name in (SPEC if candidate else ("Challenge.lean",))})
    protected = {}
    for name, source in files.items():
        target = path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        protected[name] = frozen[source.relative_to(ROOT).as_posix()]
        require(digest(target) == protected[name], f"Staged bytes differ: {name}")
    libraries = ["Challenge"]
    if candidate:
        libraries += sorted(Path(f).stem for f in files if f.endswith(".lean") and f != "Challenge.lean")
    (path / "lakefile.toml").write_text(
        'name = "Multiplicity"\nfixedToolchain = true\n'
        + "".join(f'\n[[lean_lib]]\nname = "{name}"\n' for name in libraries)
        + '\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"\n'
        + f'rev = "{read_json(PINS)["mathlib"]}"\n', encoding="utf-8")
    protected["lakefile.toml"] = digest(path / "lakefile.toml")
    return protected


def check_protected(path, protected):
    for name, expected in protected.items():
        require(digest(path / name) == expected, f"Protected bytes changed: {name}")


def prepare_dependencies(run, shared, frozen):
    bootstrap = run.work / "dependencies"
    protected = stage(bootstrap, frozen, candidate=False)
    run.env["MATHLIB_CACHE_DIR"] = str(run.work / "mathlib-cache")
    lake = run.lean / "bin/lake"
    run.command("trusted-mathlib-cache", [lake, "exe", "cache", "get"], cwd=bootstrap, timeout=2400)
    run.command("trusted-mathlib-build", [lake, "build", "Mathlib"], cwd=bootstrap, timeout=2400)
    run.command("trusted-challenge-build", [lake, "build", "Challenge"], cwd=bootstrap, timeout=600)
    check_protected(bootstrap, protected)
    packages = bootstrap / ".lake/packages"
    revisions = {}
    for dependency in read_json(bootstrap / "lake-manifest.json")["packages"]:
        name = dependency["name"]
        _, head = run.command(f"dependency-{name}", ["git", "rev-parse", "HEAD"], cwd=packages / name)
        _, status = run.command(f"dependency-clean-{name}", ["git", "diff", "--name-only", "HEAD"],
                                cwd=packages / name)
        require(head.strip() == dependency["rev"] and not status.strip(),
                f"Pinned dependency differs: {name}")
        revisions[name] = head.strip()
    identity = shared["tree_identity"](packages)
    shared["save_json"](run.evidence / "dependencies.json", identity)
    run.receipt["dependencies"] = {
        "revisions": revisions,
        "lock_sha256": protected["lake-manifest.json"],
        "inventory_sha256": digest(run.evidence / "dependencies.json"),
        "cache": "Official Mathlib cache prepared without candidate source",
    }
    run.receipt["checks"]["dependencies"] = "passed"
    run.flush()
    return packages, identity


def imported_admission(run, preflight):
    path = run.work / "imported-admission"
    path.mkdir()
    (path / "lean-toolchain").write_text((PACKAGE / "lean/lean-toolchain").read_text(), encoding="utf-8")
    (path / "lakefile.toml").write_text(
        'name = "admission_control"\n'
        + "".join(f'\n[[lean_lib]]\nname = "{name}"\n'
                  for name in ("Challenge", "Admitted", "Solution")), encoding="utf-8")
    (path / "Challenge.lean").write_text("theorem preflight : True := True.intro\n", encoding="utf-8")
    (path / "Admitted.lean").write_text("theorem admitted : True := by sorry\n", encoding="utf-8")
    (path / "Solution.lean").write_text("import Admitted\ntheorem preflight : True := admitted\n", encoding="utf-8")
    config = read_json(HERE / "config.json")
    config["theorem_names"] = ["preflight"]
    (path / "config.json").write_text(json.dumps(config) + "\n", encoding="utf-8")
    protected = {file.name: digest(file) for file in path.iterdir()}
    run.command("imported-admission-lake-update", [run.lean / "bin/lake", "update"], cwd=path)
    code, output = run.command(
        "imported-admission-comparator", preflight.systemd_command(path, run.lean, run.comparator, run.env),
        cwd=path, allow_failure=True, timeout=360)
    preflight.check_comparator("axiom", code, output)
    require("Illegal axiom detected: 'sorryAx'" in output and "Building Solution" in output,
            "Imported admission did not reach the expected rejection")
    check_protected(path, protected)
    run.receipt["checks"]["imported-admission"] = "passed"
    run.flush()


def check_comparison(preflight, code, output):
    preflight.check_comparator("valid", code, output)
    lines = output.splitlines()
    for module in ("Challenge", "Solution"):
        require(f"Building {module}" in lines, f"Missing {module} source build")
        suffix = f"] from {module}"
        exports = [line for line in lines if line.startswith("Exporting #[") and line.endswith(suffix)]
        require(len(exports) == 1, f"Missing or ambiguous {module} export")
        names = exports[0][len("Exporting #["):-len(suffix)].split(", ")
        require(all(names.count(target) == 1 for target in TARGETS), f"Wrong {module} export targets")


def run_hosted(work, frozen):
    # Both imported helpers and the C boundary probe are validated in check_inputs.
    import runpy
    shared = runpy.run_path(str(ROOT / HELPERS[2]))
    preflight = sys.modules["preflight"]
    preflight.PINS = PINS
    pins = read_json(PINS)
    require(preflight.LANDRUN == pins["landrun"], "Landrun pin mismatch")
    work = shared["validate_work_dir"](work)
    work.mkdir()
    run = preflight.Preflight(work)
    run.receipt.update(scope="Fresh isolated WronskianZeros source verification", targets=TARGETS,
                       source_manifest_sha256=digest(MANIFEST))
    shutil.copyfile(MANIFEST, run.evidence / MANIFEST.name)
    try:
        require("GITHUB_SHA" in run.env, "The hosted checkout identity is required")
        shared["check_capacity"](run, "setup", shared["SETUP_GIB"])
        run.setup()
        nanoda = run.work / "tools/nanoda"
        run.command("nanoda-soundness-fix-ancestry",
                    ["git", "merge-base", "--is-ancestor", pins["nanoda_rec_field_fix"], pins["nanoda"]],
                    cwd=nanoda)
        for fixture in ("valid", "mismatch", "axiom"):
            run.fixture(fixture)
        imported_admission(run, preflight)
        packages, dependencies = prepare_dependencies(run, shared, frozen)
        path = run.work / "candidate"
        protected = stage(path, frozen, candidate=True)
        build = path / ".lake"
        build.mkdir()
        (build / "packages").symlink_to(packages, target_is_directory=True)
        shared["save_json"](run.evidence / "candidate-inputs.json", protected)
        shared["check_capacity"](run, "proof", shared["PROOF_GIB"])
        command = shared["proof_command"](run, path)
        code, output = run.command("wronskian-comparison", command, cwd=path,
                                   allow_failure=True, timeout=shared["RUNTIME"] + 60)
        check_comparison(preflight, code, output)
        check_protected(path, protected)
        require(shared["tree_identity"](packages) == dependencies, "Protected dependencies changed")
        require(check_inputs() == frozen, "Frozen inputs changed during verification")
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
    mode.add_argument("--stage", type=Path, metavar="DIRECTORY")
    mode.add_argument("--run", type=Path, metavar="WORK_DIRECTORY")
    args = parser.parse_args()
    if args.freeze:
        frozen = inventory()
        with MANIFEST.open("x", encoding="utf-8", newline="\n") as stream:
            json.dump(frozen, stream, indent=2)
            stream.write("\n")
    else:
        frozen = check_inputs()
        if args.run is not None:
            return run_hosted(args.run, frozen)
        if args.stage is not None:
            stage(args.stage, frozen, candidate=True)
    print(f"Verified the identity of {len(frozen)} files for two Lean comparison targets.")
    return 0


if __name__ == "__main__":
    if not sys.flags.isolated:
        raise SystemExit("Run with Python isolated mode: python3 -I -B verify.py")
    raise SystemExit(main())
