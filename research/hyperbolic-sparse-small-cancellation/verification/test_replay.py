#!/usr/bin/env python3
"""Focused rejection tests for the portable private replay."""
from contextlib import redirect_stderr, redirect_stdout
import importlib.util
import io
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest


PACKAGE = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("sparse_group_replay", PACKAGE/"replay.py")
replay = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(replay)


class ReplayControls(unittest.TestCase):
    def rejection(self, package, host, out):
        prior = set(out.iterdir())
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            code = replay.run_replay(host, out, package)
        self.assertEqual(code, 1)
        created, = set(out.iterdir()) - prior
        receipt = json.loads((created/"receipt.json").read_bytes())
        self.assertEqual(receipt["status"], "failed")
        self.assertEqual(receipt["run_id"], created.name)
        return receipt

    def test_mutated_frozen_source_fails_before_environment_and_old_success_survives(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            out = root/"receipts"
            old = out/"earlier"/"receipt.json"
            old.parent.mkdir(parents=True)
            original = b'{"status":"passed","run_id":"earlier"}\n'
            old.write_bytes(original)
            package = root/"changed"
            shutil.copytree(PACKAGE, package)
            file = package/"src/SplitRelators.lean"
            raw = file.read_bytes()
            original_order = "signed letter r backward j * first⁻¹".encode()
            self.assertIn(original_order, raw)
            file.write_bytes(raw.replace(original_order, "first⁻¹ * signed letter r backward j".encode(), 1))
            receipt = self.rejection(package, root/"missing checkout", out)
            self.assertEqual(receipt["stage"], "integrity")
            self.assertIn("SHA-256 mismatch", receipt["error"]["message"])
            self.assertEqual(old.read_bytes(), original)

    def test_wrong_checkout_creates_separate_failed_receipts(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            out = root/"runs"
            out.mkdir()
            first = self.rejection(PACKAGE, root/"absent A", out)
            saved = (out/first["run_id"]/"receipt.json").read_bytes()
            second = self.rejection(PACKAGE, root/"absent B", out)
            self.assertEqual([first["stage"], second["stage"]], ["environment"]*2)
            self.assertNotEqual(first["run_id"], second["run_id"])
            self.assertEqual((out/first["run_id"]/"receipt.json").read_bytes(), saved)

    def test_equal_bytes_in_another_directory_do_not_satisfy_module_resolution(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            private = root/"private"/"Audit.olean"
            private.parent.mkdir()
            private.write_bytes(b"same")
            other = root/"Audit.olean"
            other.write_bytes(private.read_bytes())
            replay.check_dependencies(str(private), root, {"Audit":private})
            with self.assertRaisesRegex(ValueError, "different direct import"):
                replay.check_dependencies(str(other), root, {"Audit":private})

    def test_catalogue_placeholder_is_rejected_in_a_clean_conclusion(self):
        with self.assertRaisesRegex(ValueError, "Named transitive axiom"):
            replay.validate_named("'T' depends on axioms: [propext, Classical.choice, Quot.sound, sorryAx]", {"T":sorted(replay.ALLOWED)})

    def test_dropped_private_proof_invalidates_full_inventory(self):
        reference = json.loads((PACKAGE/"verification/expected-kernel.json").read_bytes())
        original = (PACKAGE/"verification/reference-run/logs/ReviewAudit.log").read_text().splitlines()
        missing = next(n for n in reference["declarations"] if n.startswith("_private.SplitRelators.")
                       and "splitWord" in n)
        filtered = [line for line in original if not
                    (line.startswith("DECL ") and json.loads(line[5:])["name"] == missing)]
        self.assertEqual(len(filtered), len(original) - 1)
        with self.assertRaisesRegex(ValueError, "private or generated"):
            replay.validate_inventory("\n".join(filtered), reference)


if __name__ == "__main__":
    unittest.main(verbosity=2)
