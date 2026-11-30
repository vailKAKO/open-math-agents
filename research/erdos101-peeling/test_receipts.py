"""Check failure reporting and the source inventory without starting Lean."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import replay


class ReceiptTests(unittest.TestCase):
    def test_parallel_missing_checkouts_preserve_distinct_failures_and_prior_success(self):
        with TemporaryDirectory() as temp:
            base = Path(temp)
            prior = base / "earlier" / "replay.json"
            prior.parent.mkdir()
            prior.write_text('{"status":"passed"}')
            argv = [sys.executable, "-B", str(replay.PACKAGE / "replay.py"),
                    "--fc", str(base / "missing"), "--output", str(base)]
            with ThreadPoolExecutor(max_workers=2) as pool:
                jobs = [pool.submit(subprocess.run, argv, cwd=base, capture_output=True) for _ in range(2)]
                self.assertEqual([job.result().returncode for job in jobs], [1, 1])
            self.assertEqual(json.loads(prior.read_text()), {"status": "passed"})
            fresh = [json.loads(f.read_text()) for f in base.glob("*/replay.json") if f != prior]
            self.assertEqual(len({row["run_id"] for row in fresh}), 2)
            for row in fresh:
                self.assertEqual((row["status"], row["current_stage"]), ("failed", "environment"))
                self.assertEqual(row["driver_sha256"], replay.digest(replay.PACKAGE / "replay.py"))

    def test_module_exception_records_the_failed_module_and_completed_fixture(self):
        with TemporaryDirectory() as temp:
            argv = ["replay.py", "--fc", temp, "--output", temp]
            with patch.object(sys, "argv", argv), patch.object(replay, "check_environment",
                    return_value=("lean", {"LEAN_PATH": ""}, "test compiler")), patch.object(
                    replay, "check_module", side_effect=RuntimeError("injected module failure")):
                with redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                    self.assertEqual(replay.main(), 1)
            receipt, = Path(temp).glob("*/replay.json")
            row = json.loads(receipt.read_text())
            self.assertEqual((row["status"], row["current_stage"]), ("failed", replay.ORIGINAL))
            self.assertEqual(row["coordinate_fixture"]["line_part_incidence_checks"], 128000)
            self.assertEqual(row["error"], {"type": "RuntimeError", "message": "injected module failure"})

    def test_missing_final_control_cannot_pass_inventory_validation(self):
        provenance = json.loads((replay.PACKAGE / "provenance.json").read_text())
        provenance["modules"].pop()
        with self.assertRaisesRegex(ValueError, "all seven pinned modules"):
            replay.validate_sources(provenance)


if __name__ == "__main__":
    unittest.main()
