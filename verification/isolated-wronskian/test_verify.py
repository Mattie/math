"""Local checks for the frozen-input and acceptance boundaries."""

import json
from pathlib import Path
import runpy
import tempfile
import tomllib
import unittest
from unittest.mock import patch

from verify import MANIFEST, ROOT, TARGETS, check_comparison, check_inputs, stage


class PreparationTests(unittest.TestCase):
    def test_stage_separates_challenge_from_candidate(self):
        frozen = check_inputs()
        with tempfile.TemporaryDirectory() as tmp:
            for candidate, name in ((False, "trusted"), (True, "candidate")):
                path = Path(tmp) / name
                protected = stage(path, frozen, candidate=candidate)
                config = tomllib.loads((path / "lakefile.toml").read_text(encoding="utf-8"))
                libraries = [lib["name"] for lib in config["lean_lib"]]
                self.assertEqual(libraries[0], "Challenge")
                self.assertEqual(len(libraries), 128 if candidate else 1)
                self.assertEqual((path / "TheoremTwo.lean").exists(), candidate)
                self.assertEqual((path / "Paper.lean").exists(), candidate)
                self.assertEqual((path / "Solution.lean").exists(), candidate)
                self.assertFalse((path / ".lake").exists())
                self.assertEqual(set(protected), {f.relative_to(path).as_posix()
                                                  for f in path.rglob("*") if f.is_file()})

    def test_freeze_rejects_missing_and_changed_bytes(self):
        manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
        name = next(iter(manifest))
        for edited in ({**manifest, name: "0" * 64},
                       {key: sha for key, sha in manifest.items() if key != name}):
            with patch("verify.inventory", return_value=edited):
                with self.assertRaisesRegex(RuntimeError, "Frozen files changed"):
                    check_inputs()

    def test_comparison_requires_both_kernels_and_all_targets(self):
        preflight = runpy.run_path(str(ROOT / "verification/isolated-preflight/preflight.py"))
        check = preflight["check_comparator"]
        class Frontend:
            check_comparator = staticmethod(check)

        names = ", ".join(["Nat", *TARGETS, "Quot.sound"])
        diagnostics = (
            f"Building Challenge\nExporting #[{names}] from Challenge\n"
            f"Building Solution\nExporting #[{names}] from Solution\n"
            "Lean default kernel accepts the solution\nnanoda kernel accepts the solution\n"
            "Your solution is okay!\n")
        check_comparison(Frontend, 0, diagnostics)
        for modified in (diagnostics.replace("nanoda kernel accepts the solution", ""),
                         diagnostics.replace(f", {TARGETS[1]}", "", 1)):
            with self.assertRaises(RuntimeError):
                check_comparison(Frontend, 0, modified)
        with self.assertRaises(RuntimeError):
            check_comparison(Frontend, 1, diagnostics)


if __name__ == "__main__":
    unittest.main()
