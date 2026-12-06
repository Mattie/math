"""Stage the pinned, network-free solution source in Lake's scratch directory."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
RECIPES = ROOT / "recipes"
CONFIG = ROOT / ".lake" / "config"
UPSTREAM = ROOT / ".lake" / "packages" / "Zeta2FourTrajectoryMatrices"
MODULE_PREFIX = "module\n\n"
PNT_SOURCE = "Zeta2FourTrajectoryMatrices/ArithmeticRate/arith_rate.lean"
TRAJECTORY_ROOT = "Zeta2FourTrajectoryMatrices"
OVERLAY_ROOT = "PiSquaredTrajectory"


def git_source(revision, path):
    return subprocess.check_output(
        ["git", "-C", str(UPSTREAM), "show", f"{revision}:{path}"]
    ).decode("utf-8")


def module_source(source):
    source = source.removeprefix(MODULE_PREFIX)
    imports = list(re.finditer(r"^import [^\n]+\n", source, flags=re.MULTILINE))
    end = imports[-1].end() if imports else 0
    header = re.sub(r"^import ", "public import ", source[:end], flags=re.MULTILINE)
    header = header.replace(f"public import {TRAJECTORY_ROOT}.", f"public import {OVERLAY_ROOT}.")
    # The legacy proofs used Mathlib declarations carried by private transitive imports.
    prelude = MODULE_PREFIX + "public import Mathlib\n"
    return prelude + header + "\n@[expose] public section\n" + source[end:]


def stage():
    pin = json.loads((RECIPES / "pins.json").read_text())["upstream"]["commit"]
    revision = subprocess.check_output(
        ["git", "-C", str(UPSTREAM), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != pin:
        raise ValueError(f"expected trajectory revision {pin}, got {revision}")
    CONFIG.mkdir(parents=True, exist_ok=True)
    output = CONFIG / "palomar-sources"

    with tempfile.TemporaryDirectory(dir=CONFIG) as scratch:
        raw = Path(scratch)
        for recipe in RECIPES.glob("*.lean"):
            (raw / recipe.name).write_bytes(recipe.read_bytes().removeprefix(MODULE_PREFIX.encode()))
        pnt = ROOT / "third-party" / "pnt"
        for path in pnt.rglob("*.lean"):
            target = raw / path.relative_to(pnt)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(path.read_bytes().removeprefix(MODULE_PREFIX.encode()))
        for part in ("numerator", "local", "chamber"):
            subprocess.run(
                [sys.executable, "-B", str(RECIPES / f"prepare_kernel_{part}.py"), str(UPSTREAM), str(raw)],
                check=True,
            )

        source = git_source(pin, PNT_SOURCE)
        old = "axiom prime_number_theorem :\n    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)"
        if source.count(old) != 1:
            raise ValueError("expected exactly one pinned prime number theorem declaration")
        theorem = old.replace("axiom", "theorem", 1) + " :=\n  PrimeNumeratorPNT.prime_number_theorem"
        patched = raw / PNT_SOURCE
        patched.parent.mkdir(parents=True, exist_ok=True)
        patched.write_bytes(("import PrimeNumeratorPNT\n" + source.replace(old, theorem)).encode())

        expected = {
            path: digest for digest, path in
            (line.split("  ", 1) for line in (RECIPES / "source-sha256.txt").read_text().splitlines())
        }
        actual = {
            path.relative_to(raw).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in raw.rglob("*.lean")
        }
        if expected != actual:
            differences = sorted(
                name for name in expected.keys() | actual.keys() if expected.get(name) != actual.get(name)
            )
            raise ValueError(f"historical source hashes differ: {', '.join(differences)}")

        for path in (UPSTREAM / TRAJECTORY_ROOT).rglob("*.lean"):
            target = raw / path.relative_to(UPSTREAM)
            if not target.exists():
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(path.read_bytes())
        for path in raw.rglob("*.lean"):
            transformed = module_source(path.read_text(encoding="utf-8"))
            name = path.relative_to(raw)
            if name.parts[0] == TRAJECTORY_ROOT:
                name = Path(OVERLAY_ROOT, *name.parts[1:])
            if len(transformed.splitlines()) > 10_000:
                raise ValueError(f"generated Lean source exceeds 10,000 lines: {name}")
            target = output / name
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.exists() or target.read_bytes() != transformed.encode():
                target.write_bytes(transformed.encode())


if __name__ == "__main__":
    stage()
