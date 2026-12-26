"""Regression checks for publication verification, without Lean or network access."""
from pathlib import Path
import hashlib
import importlib.util
import json
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PACKAGES = sorted((ROOT/'preprints').iterdir())
# Papers may instead link to an existing proof package in formalizations/.
LEAN_PACKAGES = [p for p in PACKAGES if (p/'lean/lean-toolchain').is_file()]
COMPARATOR_PACKAGES = [p for p in LEAN_PACKAGES if (p/'lean/comparator.json').is_file()]
PROOF_PACKAGES = [p for p in LEAN_PACKAGES if (p/'scripts/check-axioms.py').is_file()]

def load(path):
    spec=importlib.util.spec_from_file_location(path.stem,path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module

audit = load(PROOF_PACKAGES[0]/'scripts/check-axioms.py')
upstream = load(Path(__file__).with_name('check-upstream.py'))
assets = load(Path(__file__).with_name('check-release-assets.py'))

class VerificationTests(unittest.TestCase):
    def test_all_lean_packages_have_axiom_checks(self):
        covered = set(PROOF_PACKAGES) | set(COMPARATOR_PACKAGES) | {upstream.DIGIT_PROJECT}
        self.assertEqual(set(LEAN_PACKAGES), covered)

    def test_digit_project_axioms(self):
        lean = upstream.DIGIT_PROJECT / 'lean'
        receipt = (lean/'verification.json').read_bytes()
        self.assertEqual(hashlib.sha256(receipt).hexdigest(),
                         '9ef8aa81151e8275aa3634998eef3ce16696791057b6974897f192ab70a227fd')
        record = json.loads(receipt)
        self.assertEqual(record['source_inventory_sha256'], upstream.DIGIT_INVENTORY)
        targets = {'PiHeadline.digit_counts', 'PiHeadline.rational_count'}
        self.assertEqual(set(record['theorems']), targets)
        self.assertEqual(audit.check('\n'.join(record['checked_statements']), targets), 2)

    def test_comparator_axioms(self):
        for package in COMPARATOR_PACKAGES:
            with self.subTest(package=package.name):
                config = json.loads((package/'lean/comparator.json').read_bytes())
                self.assertIsInstance(config['permitted_axioms'], list)
                self.assertLessEqual(set(config['permitted_axioms']), audit.ALLOWED)

    def test_helpers_identical(self):
        contents=[(p/'scripts/check-axioms.py').read_bytes() for p in PROOF_PACKAGES]
        self.assertTrue(contents, 'No publication packages found')
        self.assertEqual(len(set(contents)),1)

    def test_permitted_subsets_and_multiline(self):
        for text in ["'target' depends on axioms: [propext,\n Classical.choice, Quot.sound]",
                     "'target' depends on axioms: []", "'target' does not depend on any axioms"]:
            self.assertEqual(audit.check(text,{'target'}),1)

    def test_forbidden_axioms(self):
        for name in ['sorryAx','Test.extra','Lean.ofReduceBool']:
            with self.assertRaisesRegex(ValueError,'Unpermitted'):
                audit.check(f"'target' depends on axioms: [{name}]",{'target'})

    def test_missing_and_malformed_reports(self):
        for text in ['',"'other' depends on axioms: []", "'target' depends on axioms: [propext",
                     "'target' depends on axioms: [propext,]", "'target' depends on axioms: [propext] trailing depends on axioms: broken"]:
            with self.assertRaises(ValueError):
                audit.check(text,{'target'})
        with self.assertRaises(ValueError): audit.check('',set())

    def test_inventory_and_content_changes(self):
        for actual in [{},{'a':'one','b':'two'},{'a':'changed'}]:
            with self.assertRaises(ValueError):upstream.compare({'a':'one'},actual)
        upstream.compare({'a':'one'},{'a':'one'})

    def test_audit_cli_fails_closed(self):
        import sys
        with tempfile.TemporaryDirectory() as temporary:
            p=Path(temporary)/'audit.log';p.write_text("'target' depends on axioms: [sorryAx]")
            result=subprocess.run([sys.executable,str(PROOF_PACKAGES[0]/'scripts/check-axioms.py'),str(p),'--expect','target'],capture_output=True)
            self.assertNotEqual(result.returncode,0)
            self.assertIn(b'sorryAx',result.stderr)

    def test_export_identity_checks(self):
        import gzip, hashlib
        with tempfile.TemporaryDirectory() as temporary:
            root=Path(temporary);p=root/'proof.gz';raw=b'known export bytes'
            data=gzip.compress(raw,mtime=0);p.write_bytes(data)
            row={'file':p.name,'compressed_bytes':len(data),'compressed_sha256':hashlib.sha256(data).hexdigest(),
                 'uncompressed_bytes':len(raw),'uncompressed_sha256':hashlib.sha256(raw).hexdigest()}
            assets.verify(root,[row])
            with self.assertRaises(ValueError):assets.verify(root,[row|{'uncompressed_sha256':'bad'}])
            p.write_bytes(data+b'changed')
            with self.assertRaises(ValueError):assets.verify(root,[row])

    def test_generated_markdown_is_ignored(self):
        import sys
        # These are disposable generated artifacts; no tracked source is touched.
        for package in PACKAGES:
            checker = package/'scripts/check-publication.py'
            if not checker.is_file():
                continue
            runtime = 'lean/.lake' if (package/'lean/lean-toolchain').is_file() else '.work'
            generated=package/runtime/'publication-regression'
            generated.mkdir(parents=True,exist_ok=True)
            document=generated/'README.md'
            self.assertFalse(document.exists())
            try:
                document.write_text('[dependency link](missing-lean-toolchain)')
                result=subprocess.run([sys.executable,'-I',str(checker)],capture_output=True,text=True)
                self.assertEqual(result.returncode,0,result.stdout+result.stderr)
            finally:
                document.unlink();generated.rmdir()

if __name__ == '__main__':
    unittest.main()
