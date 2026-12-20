"""Build the listed Lean sources from an empty private object directory.

Use Python 3.10+ with assertions enabled and the specified Lean binary.
Mathlib-based projects also require Git and the pinned, built dependencies.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|sorryAx|run_tac|elab)\b")
ROOT = Path(__file__).resolve().parents[1]


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def stamp():
    return datetime.now(timezone.utc).isoformat()


def sources(directory, cfg):
    ordered = []
    external = set()
    def visit(name):
        if name=="Init" or re.fullmatch(r"Mathlib(\.[A-Za-z_]\w*)+",name):
            external.add(name)
            return
        if not re.fullmatch(r"[A-Za-z]\w*",name):
            raise ValueError(name)
        src = directory/(name+".lean")
        if src in ordered:
            return
        code = re.sub(r"/-.*?-/", "", src.read_text(encoding="utf8"), flags=re.S)
        code = re.sub(r"--[^\n]*","",code)
        if FORBIDDEN.search(code):
            raise ValueError("Review the proof tokens in "+src.name)
        for line in code.splitlines():
            if line.strip().startswith(("import ","public import ")):
                module = line.removeprefix("public ").split()[1]
                visit(module)
        ordered.append(src)
    for root in cfg["roots"]:
        visit(root)
    assert sorted(external)==cfg["externalImports"]
    assert "mathlib" in cfg or not external-{"Init"}
    assert set(ordered)==set(directory.glob("*.lean"))-{directory/"Challenge.lean"}
    assert directory/"Challenge.lean" not in ordered
    assert {name:digest(directory/name) for name in cfg["project"]}==cfg["project"]
    assert json.loads((directory/"comparator.json").read_bytes())["theorem_names"]==cfg["endpoints"]
    assert len(re.findall(r"\bsorry\b",(directory/"Challenge.lean").read_text(encoding="utf8")))==len(cfg["endpoints"])
    assert {p.name:digest(p) for p in ordered}==cfg["sources"]
    return ordered


def audit(output, names):
    """Accept exactly one complete #print axioms line for each required name."""
    result = {}
    if not names or len(set(names)) != len(names):
        raise ValueError("missing or duplicate endpoint specification")
    for line in output.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        if not match or match[1] in result or match[1] not in names:
            raise ValueError("unexpected audit output " + repr(line))
        axioms = match[2].split(", ") if match[2] else []
        if len(axioms) != len(set(axioms)) or any(not v for v in axioms):
            raise ValueError("invalid axiom list")
        extra = sorted(set(axioms)-ALLOWED)
        if extra:
            raise ValueError("forbidden axioms " + repr(extra))
        result[match[1]] = axioms
    if set(result) != set(names):
        raise ValueError("missing endpoint")
    return result


def dependencies(cfg, mathlib, packages, toolchain, receipt):
    if "mathlib" not in cfg:
        assert not mathlib and not packages
        return []
    if not mathlib:
        raise ValueError("Specify --mathlib with the pinned and built checkout.")
    lib = mathlib.resolve()
    pkg = (packages or lib/".lake/packages").resolve()
    assert (lib/"lean-toolchain").read_text().strip()==toolchain
    manifest = lib/"lake-manifest.json"
    deps = json.loads(manifest.read_text(encoding="utf8"))["packages"]
    assert {p["name"]:p["rev"] for p in deps}==cfg["packages"]
    receipt["manifestSha256"]=digest(manifest)
    receipt["checkouts"]={}
    paths = []
    for name, base, commit in [("mathlib",lib,cfg["mathlib"])]+[(n,pkg/n,r) for n,r in cfg["packages"].items()]:
        def git(*args):
            return subprocess.check_output(["git","-C",str(base),*args],encoding="utf8",
              creationflags=getattr(subprocess,"CREATE_NO_WINDOW",0),stdin=subprocess.DEVNULL).strip()
        assert Path(git("rev-parse","--show-toplevel")).resolve()==base.resolve(), name
        assert git("rev-parse","HEAD")==commit, name
        assert not git("status","--porcelain","--untracked-files=no"), name
        tree = base/".lake/build/lib/lean"
        if tree.is_dir():
            paths.append(tree)
        receipt["checkouts"][name]=dict(revision=commit,trackedClean=True,library=tree.is_dir())
    assert paths and paths[0]==lib/".lake/build/lib/lean"
    # These identities describe existing libraries. No dependencies are built here.
    direct = {}
    for m in cfg["externalImports"]:
        if m=="Init":
            continue
        p = lib/Path(*m.split("."))
        obj = paths[0]/Path(*m.split("."))
        direct[m]={"source":digest(p.with_suffix(".lean")),"object":digest(obj.with_suffix(".olean"))}
    receipt["directImports"]=direct
    return paths


def build(root, binary, cache, receipt, emit, mathlib=None, packages=None):
    directory = root/"lean"
    config = directory/"spec.json"
    cfg = json.loads(config.read_text(encoding="utf8"))
    modules = sources(directory,cfg)
    required = cfg["endpoints"]
    roots = cfg["roots"]
    assert required and all(re.fullmatch(r"[A-Za-z]\w*(\.[A-Za-z]\w*)*",n) for n in required+cfg["definitions"])
    toolchain = "leanprover/lean4:v"+cfg["version"]
    assert (directory/"lean-toolchain").read_text().strip()==toolchain
    paths = dependencies(cfg,mathlib,packages,toolchain,receipt)
    assert not any((p/src.with_suffix(".olean").name).exists() for p in paths for src in modules)
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[cache,*paths])),ELAN_TOOLCHAIN=toolchain)
    tracked = [*modules,*(directory/k for k in cfg["project"]),config,directory/"lean-toolchain",Path(__file__).resolve(),binary]
    assert not list(cache.iterdir())
    receipt.update(start=stamp(),sources=[p.name for p in modules],roots=roots,endpoints=required,
                   hashes={str(p):digest(p) for p in tracked},steps=[],
                   toolchain=toolchain,imports=cfg["externalImports"],policy=sorted(ALLOWED),
                   sourceScan="no flagged proof tokens found by the comment-stripping screen")
    def invoke(args, cwd, timeout=3600):
        start = time.monotonic()
        emit("Checking "+args[-1])
        proc = subprocess.run(args, env=env, cwd=cwd, stdin=subprocess.DEVNULL,
                              capture_output=True, encoding="utf-8", timeout=timeout,
                              creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        out = (proc.stdout+proc.stderr).strip()
        item = dict(command=args, cwd=str(cwd), output=out, exit=proc.returncode,
                    seconds=round(time.monotonic()-start, 3))
        receipt["steps"].append(item)
        emit(out)
        emit("exit %d seconds %.3f" % (proc.returncode, item["seconds"]))
        if proc.returncode:
            raise RuntimeError("failed " + repr(args))
        return out
    binary = str(binary)
    version = invoke([binary, "--version"], directory)
    assert "version "+cfg["version"]+"," in version and cfg["commit"] in version
    receipt["version"] = version
    options = [binary,"-DwarningAsError=true","-DautoImplicit=false","-j4","-s","131072","-M","24576"]

    def report(mods, names, file):
        source = "".join("import "+m+"\n" for m in mods)+"".join("#print axioms "+n+"\n" for n in names)
        (cache / file).write_text(source, encoding="utf-8")
        out = invoke([*options, file], cache)
        receipt["steps"][-1]["probe"] = source
        return audit(out, names)

    fixture = ("theorem auditGood : True := True.intro\n"
               "theorem auditHole : False := by sorry\n"
               "axiom auditForeign : False\n")
    (cache/"AuditInputs.lean").write_text(fixture, encoding="utf-8")
    invoke([binary, "-o", "AuditInputs.olean", "AuditInputs.lean"], cache)
    receipt["steps"][-1]["probe"] = fixture
    controls = {}
    for endpoint, expected in (("auditGood", None), ("auditHole", "sorryAx"), ("auditForeign", "auditForeign")):
        try:
            actual = report(["AuditInputs"], [endpoint], "CheckProbe.lean")
        except ValueError as exc:
            if expected is None or str(exc) != f"forbidden axioms ['{expected}']":
                raise
            controls[endpoint] = str(exc)
        else:
            assert expected is None and actual == {endpoint:[]}
            controls[endpoint] = "accepted"
    for bad in ("", "invalid", "'t' depends on axioms: []", "'t' does not depend on any axioms\n"*2,
                "'t' does not depend on any axioms\n'k' does not depend on any axioms"):
        try:
            audit(bad, ["t"])
        except ValueError:
            continue
        raise AssertionError(bad)
    receipt["controls"] = controls
    emit("controls "+str(controls))
    # The temporary fixture and its exports are absent from the source build.
    for p in cache.iterdir():
        assert p.name.startswith(("AuditInputs.", "CheckProbe."))
        p.unlink()
    assert not list(cache.iterdir())
    for module in modules:
        obj = cache / module.with_suffix(".olean").name
        out = invoke([*options, "-o", str(obj), module.name], directory)
    receipt["output"] = out
    receipt["axiomAudit"] = report(roots, required, "CheckEndpoints.lean")
    types = ("".join("import "+m+"\n" for m in roots)+"\n"+
             "".join("#print "+n+"\n" for n in cfg["definitions"])+
             "".join("#check "+n+"\n" for n in required))
    (cache/"CheckTypes.lean").write_text(types,encoding="utf8")
    receipt["types"] = invoke([*options,"CheckTypes.lean"],cache)
    receipt["steps"][-1]["probe"] = types
    for n in required+cfg["definitions"]:
        assert n in receipt["types"],n
    receipt["importsSha256"] = {p.name:digest(p) for p in cache.glob("*.olean")}
    assert set(receipt["importsSha256"])=={p.with_suffix(".olean").name for p in modules}
    assert all(digest(p)==receipt["hashes"][str(p)] for p in tracked)
    emit("All listed endpoints passed the transitive axiom policy.")
    receipt.update(exit=0,end=stamp())


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--lean",type=Path,required=True)
    cli.add_argument("--mathlib",type=Path)
    cli.add_argument("--packages",type=Path)
    cli.add_argument("--receipt",type=Path)
    args = cli.parse_args()
    result = {}
    with tempfile.TemporaryDirectory(prefix="source_") as tmp:
        build(ROOT,args.lean.absolute(),Path(tmp),result,lambda s: print(s,flush=True),args.mathlib,args.packages)
    if args.receipt:
        with args.receipt.open("x",encoding="utf-8") as out:
            json.dump(result,out,indent=2,ensure_ascii=False)


if __name__=="__main__":
    main()
