"""Check the manuscript, its companion inputs, and the recorded build."""

from hashlib import sha256
import json
from pathlib import Path


PAPER = Path(__file__).resolve().parents[1]
REPO = PAPER.parents[1]


def read_json(name):
    return json.loads((PAPER / name).read_text(encoding="utf-8"))


def check_hashes(files, *, root):
    for name, expected in files.items():
        path = (PAPER / name).resolve()
        if not path.is_relative_to(root) or not path.is_file():
            raise ValueError(f"Missing or out-of-scope publication file: {name}")
        actual = sha256(path.read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"Publication file changed: {name}")


def main():
    manifest = read_json("evidence/manifest.json")
    files = manifest["files"]
    required = {
        "README.md", "VERIFY.md", "SOURCE-MAP.md", "paper.pdf", "build/main.tex",
        "build/PiTwoCaseBridge-2026-11-26.zip", "scripts/check-publication.py",
        "evidence/build.json", "evidence/fresh-replay.json", "evidence/pdf-inspection.json",
    }
    if not required <= files.keys():
        raise ValueError(f"Missing publication manifest entries: {sorted(required - files.keys())}")
    check_hashes(files, root=PAPER)
    check_hashes(manifest["companion"]["input_files"], root=REPO)

    build = read_json("evidence/build.json")
    inspection = read_json("evidence/pdf-inspection.json")
    if build["source_sha256"] != files["build/main.tex"]:
        raise ValueError("TeX source does not match the build receipt")
    if not build["pdf_sha256"] == inspection["pdf_sha256"] == files["paper.pdf"]:
        raise ValueError("PDF does not match the build and inspection receipts")
    for attachment in inspection["attachments"]:
        if attachment["sha256"] != files["build/" + attachment["file"]]:
            raise ValueError("Embedded companion does not match the source archive")
    print("Publication integrity passed for the preprint, build records, and Lean companion.")


if __name__ == "__main__":
    main()
