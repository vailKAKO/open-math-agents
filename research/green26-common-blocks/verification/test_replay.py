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
spec = importlib.util.spec_from_file_location("green26_replay", PACKAGE/"replay.py")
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
                    proof = package/"src/Green26Structured.lean"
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
                    self.assertIn("SHA-256 mismatch: src/Green26Structured.lean", receipt["error"]["message"])

    def test_same_name_and_bytes_in_foreign_import_directory_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            expected = root/"private"/"Green26Structured.olean"
            wrong = root/"cached"/"Green26Structured.olean"
            for obj in (expected, wrong):
                obj.parent.mkdir()
                obj.write_bytes(b"same bytes")
            replay.check_dependencies(str(expected), root, {"Green26Structured":expected})
            with self.assertRaisesRegex(ValueError, "different direct import object"):
                replay.check_dependencies(str(wrong), root, {"Green26Structured":expected})

    def test_catalogue_admissions_are_distinct_from_research_axioms(self):
        expected = json.loads((PACKAGE/"verification/expectations.json").read_bytes())
        text = "\n".join(f"'{name}' depends on axioms: [{', '.join(deps)}]" for name,deps in
                         expected["catalogue_positive_controls"].items())
        _, positive = replay.check_axioms(text, "CatalogueControls", expected)
        self.assertEqual(set(positive), replay.PLACEHOLDERS)
        with self.assertRaisesRegex(ValueError, "placeholder control"):
            replay.check_axioms(text.replace(", sorryAx", "", 1), "CatalogueControls", expected)
        valid = (PACKAGE/"verification/independent/logs/Green26Structured.log").read_text()
        with self.assertRaisesRegex(ValueError, "transitive axiom reports differ"):
            replay.check_axioms(valid.replace("[propext", "[sorryAx, propext", 1), replay.PROOF, expected)

    def test_generated_declaration_omission_detected(self):
        expected = json.loads((PACKAGE/"verification/expectations.json").read_bytes())
        text = (PACKAGE/"verification/independent/logs/GraphAudit.log").read_text()
        decls, _ = replay.compare_graph(text, expected)
        self.assertEqual(sum(map(len, decls.values())), 37)
        changed = text.replace("G26_DECL Green26Structured _private.", "OMITTED Green26Structured _private.", 1)
        with self.assertRaisesRegex(ValueError, "declaration audit differs"):
            replay.compare_graph(changed, expected)

    def test_same_edge_count_with_changed_dependency_is_rejected(self):
        expected = json.loads((PACKAGE/"verification/expectations.json").read_bytes())
        lines = (PACKAGE/"verification/independent/logs/GraphAudit.log").read_text().splitlines()
        i = next(i for i,line in enumerate(lines) if line.startswith("G26_EDGE ") and line.endswith(" OMA.solution"))
        lines[i] = lines[i].removesuffix(" OMA.solution") + " OMA.otherSolution"
        with self.assertRaisesRegex(ValueError, "reference graph differs"):
            replay.compare_graph("\n".join(lines), expected)


if __name__ == "__main__":
    unittest.main(verbosity=2)
