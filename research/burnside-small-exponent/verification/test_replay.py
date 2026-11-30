"""Regression tests for the integrity, private-import and axiom boundaries of the replay."""
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

PACKAGE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("burnside_replay", PACKAGE/"replay.py")
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)


class ReplayTests(unittest.TestCase):
    def test_distinct_failures_preserve_earlier_receipt(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            package = root/"relocated proof package"
            shutil.copytree(PACKAGE, package, ignore=shutil.ignore_patterns("reference-run", "__pycache__"))
            out = root/"out with spaces"
            old = out/"earlier-success"/"receipt.json"
            old.parent.mkdir(parents=True)
            sentinel = b'{"status":"passed","run_id":"earlier-success"}\n'
            old.write_bytes(sentinel)
            command = [sys.executable, "-I", "-B", str(package/"replay.py"), "--fc", str(root/"missing fc"),
                       "--out", str(out)]
            for index, expected_stage in enumerate(("environment", "integrity"), start=1):
                before = set(out.iterdir())
                if expected_stage == "integrity":
                    proof = package/"src/BurnsideSmallExponent.lean"
                    proof.write_bytes(proof.read_bytes()+b"\n")
                result = subprocess.run(command, cwd=root, capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0)
                current, = set(out.iterdir()) - before
                receipt = json.loads((current/"receipt.json").read_bytes())
                self.assertEqual((receipt["status"], receipt["stage"]), ("failed", expected_stage))
                self.assertEqual(receipt["driver_sha256"], replay.sha((package/"replay.py").read_bytes()))
                self.assertEqual(receipt["provenance_sha256"], replay.SPEC_SHA)
                self.assertEqual(current.name, receipt["run_id"])
                self.assertEqual(len(list(out.iterdir())), index+1)
                self.assertEqual(old.read_bytes(), sentinel)
                if expected_stage == "integrity":
                    self.assertIn("SHA-256 mismatch: src/BurnsideSmallExponent.lean", receipt["error"]["message"])

    def test_same_name_and_bytes_in_foreign_import_directory_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            expected = root/"private"/"Controls.olean"
            wrong = root/"cached"/"Controls.olean"
            for obj in (expected, wrong):
                obj.parent.mkdir()
                obj.write_bytes(b"same bytes")
            replay.check_dependencies(str(expected), root, {"Controls":expected})
            with self.assertRaisesRegex(ValueError, "different direct import object"):
                replay.check_dependencies(str(wrong), root, {"Controls":expected})

    def test_placeholder_is_required_only_for_the_catalogue_constant(self):
        expected = json.loads((PACKAGE/"verification/axiom-expectations.json").read_bytes())
        text = (PACKAGE/"verification/independent/controls.log").read_text()
        _, control = replay.check_axioms(text, "Controls", expected)
        self.assertIn("sorryAx", control[replay.PLACEHOLDER])
        with self.assertRaisesRegex(ValueError, "placeholder control"):
            replay.check_axioms(text.replace("sorryAx, ", ""), "Controls", expected)
        first = "'BurnsideReview.native_iff' depends on axioms: ["
        with self.assertRaisesRegex(ValueError, "Named transitive axioms differ"):
            replay.check_axioms(text.replace(first, first+"sorryAx, "), "Controls", expected)

    def test_generated_declaration_omission_detected(self):
        expected = json.loads((PACKAGE/"verification/axiom-expectations.json").read_bytes())
        rows = [f"FROZEN_DECL {name} [{','.join(deps)}]" for name,deps in
                expected["all_frozen_constants"].items()]
        self.assertEqual(len(replay.all_constants("\n".join(rows), expected)), 115)
        removed = next(row for row in rows if "._proof_" in row)
        with self.assertRaisesRegex(ValueError, "inventory differs"):
            replay.all_constants("\n".join(row for row in rows if row != removed), expected)


if __name__ == "__main__":
    unittest.main(verbosity=2)
