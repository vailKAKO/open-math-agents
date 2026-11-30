"""Check replay failures without invoking Lean."""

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


class ReportingTests(unittest.TestCase):
    def test_missing_checkout_replaces_an_earlier_success(self):
        with TemporaryDirectory() as temp:
            folder = Path(temp)
            report = folder / "last.json"
            report.write_text('{"status":"passed","run_id":"old"}')
            result = subprocess.run([sys.executable, "-B", str(replay.PACKAGE / "replay.py"),
                                     "--fc", str(folder / "missing"), "--report", str(report)],
                                    cwd=folder, capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            row = json.loads(report.read_text())
            self.assertNotEqual(row["run_id"], "old")
            self.assertEqual((row["current_stage"], row["status"]), ("environment", "failed"))
            self.assertEqual(row["driver_sha256"], replay.digest(replay.PACKAGE / "replay.py"))

    def test_module_exception_keeps_the_module_name_and_failure(self):
        with TemporaryDirectory() as temp:
            report = Path(temp) / "run.json"
            argv = ["replay.py", "--fc", temp, "--report", str(report)]
            with patch.object(sys, "argv", argv), patch.object(replay, "check_environment",
                    return_value=("lean", {"LEAN_PATH": ""}, "test compiler")), patch.object(
                    replay, "check_module", side_effect=RuntimeError("injected module failure")):
                with redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                    self.assertEqual(replay.main(), 1)
            row = json.loads(report.read_text())
            self.assertEqual((row["current_stage"], row["status"]), (replay.ORIGINAL, "failed"))
            self.assertEqual(row["error"]["message"], "injected module failure")

    def test_earlier_run_cannot_publish_over_a_later_run(self):
        with TemporaryDirectory() as temp:
            report = Path(temp) / "current.json"
            replay.archive({"run_id": "older"}, report, start=True)
            replay.archive({"run_id": "newer"}, report, start=True)
            replay.archive({"run_id": "older", "status": "passed"}, report)
            self.assertEqual(json.loads(report.read_text()), {"run_id": "newer"})


if __name__ == "__main__":
    unittest.main()
