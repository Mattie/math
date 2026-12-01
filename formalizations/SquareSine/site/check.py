"""Verify the frozen site sources, parent-first order and recorded verdicts."""
import hashlib
import json
from pathlib import Path
import re
import tarfile


HERE = Path(__file__).resolve().parent
ROOT = "mo-83550"
STATEMENT = f"statements/{ROOT}.lean"
STATEMENT_HASH = "ae35ead083895e95e54159f6c8d5974138948a1d2d99450ed46822ca9163cbe8"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    with tarfile.open(HERE / "mo-83550.tar.gz", "r:gz") as archive:
        data = {}
        for entry in archive:
            require(entry.isfile() and entry.name not in data, f"Unexpected member {entry.name}")
            data[entry.name] = archive.extractfile(entry).read()

    require(data.pop("LICENSE") == (HERE.parent / "LICENSE").read_bytes(), "Archive license differs")
    require(data.pop("NOTICE") == (HERE / "NOTICE").read_bytes(), "Archive notice differs")
    order = data.pop("check-order.txt").decode().splitlines()
    sums = data.pop("sources.sha256").decode().splitlines()
    verdicts = [json.loads(line) for line in data.pop("verdicts.jsonl").splitlines()]
    require(len(order) == len(set(order)) == len(verdicts) == 357, "Incomplete inventory")
    for index, path in enumerate(order, 1):
        note = data.pop(f"notes/{index:03}.md").decode()
        require(f"[Lean source](../{path})" in note, f"Wrong source in note {index}")
        prose = note.partition("```lean")[0]
        for link in re.findall(r"\]\(([^)]+)\)", prose):
            if re.fullmatch(r"[0-9]{3}\.md", link):
                require(1 <= int(link[:3]) <= len(order), f"Broken note link {link}")
            else:
                require(link in {f"../{path}", f"../{STATEMENT}"}, f"Unexpected note link {link}")
    require(set(data) == {STATEMENT, *order}, "Unexpected or missing source")
    hashes = {name: hashlib.sha256(contents).hexdigest() for name, contents in data.items()}
    require(hashes[STATEMENT] == STATEMENT_HASH, "Catalogue statement changed")
    require(sums == [f"{hashes[p]}  {p}" for p in [STATEMENT, *order]], "Source digest mismatch")

    pending = {ROOT}
    reductions = 0
    for path, item in zip(order, verdicts):
        ident = item["problem"]
        reduce = item["type"] == "reduction"
        target = ident.rsplit(".", 1)[0] if reduce else ident
        require(target in pending, f"Unreachable, duplicate or out-of-order target {target}")
        pending.remove(target)
        expected = f"{'reductions' if reduce else 'proofs'}/{ident}.lean"
        require(path == expected == item["file"], f"Wrong file for {ident}")
        require(item["source_sha256"] == hashes[path], f"Verdict digest mismatch for {ident}")
        require(item["verdict"] == "accepted" and item["ok"] and not item["errors"]
                and item["polarity"] == "proof", f"Missing positive verdict for {ident}")
        proposition = "type_of% @OMA.S_mo_83550.main"
        parent = STATEMENT
        if target != ROOT:
            reduction, child = target.rsplit(".", 1)
            parent = f"reductions/{reduction}.lean"
            proposition = "OMA.R_" + reduction.replace("-", "_").replace(".", "_") + "." + child
        require((item["prerequisite"], item["target"]) == (parent, proposition),
                f"Wrong parent or proposition for {ident}")
        report = item["axiom_report"]
        name = repr(item["theorem"])
        if report != name + " does not depend on any axioms":
            match = re.fullmatch(re.escape(name) + r" depends on axioms: \[([^\]]+)\]", report)
            require(match and set(match[1].split(", ")) <= AXIOMS, f"Invalid axiom report for {ident}")
        require(len(data[path]) <= 512 * 1024, f"File exceeds the site cap: {path}")
        if reduce:
            reductions += 1
            hypotheses = item["hypotheses"]
            require(2 <= len(hypotheses) <= 4, f"Invalid reduction {ident}")
            pending.update(f"{ident}.H{i}" for i in range(1, len(hypotheses) + 1))
    require(not pending and reductions == 136, "Incomplete root proof tree")
    print("357 source-matched stock verdicts: 136 reductions, 221 terminal proofs, all children closed.")


if __name__ == "__main__":
    main()
