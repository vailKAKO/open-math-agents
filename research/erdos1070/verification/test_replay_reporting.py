"""Exercise the replay's failure reports without a Lean installation."""

from contextlib import redirect_stderr, redirect_stdout
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from uuid import UUID


PACKAGE = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("erdos1070_replay", PACKAGE / "replay.py")
replay = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(replay)


class ReplayReportingTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.report = self.folder / "report.json"
        self.report.write_text('{"status":"passed","run_id":"old","stages":["old result"]}')

    def load(self):
        return json.loads(self.report.read_bytes())

    def test_bad_checkout_replaces_an_old_success(self):
        result = subprocess.run([sys.executable, "-B", str(PACKAGE / "replay.py"), "--core-only",
                                 "--fc", str(self.folder / "missing"), "--report", str(self.report)],
                                cwd=self.folder, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        record = self.load()
        self.assertEqual(UUID(record["run_id"]).hex, record["run_id"])
        self.assertEqual((record["status"], record["mode"], record["current_stage"]),
                         ("failed", "core", "environment"))
        self.assertEqual(record["stages"], [])
        self.assertEqual(record["driver_sha256"], replay.digest(PACKAGE / "replay.py"))
        self.assertEqual(record["provenance_sha256"], replay.digest(PACKAGE / "provenance.json"))
        self.assertEqual(record["error"]["type"], "FileNotFoundError")
        self.assertIn("<fc>/lean-toolchain", record["error"]["message"].replace("\\", "/"))
        self.assertGreaterEqual(record["finished_utc"], record["started_utc"])

    def test_unexpected_module_exception_keeps_the_current_run_and_completed_stages(self):
        observed = []

        def check(module, *_):
            on_disk = self.load()
            self.assertEqual(on_disk["status"], "running")
            self.assertEqual(on_disk["current_stage"], module["module"])
            observed.append((on_disk["run_id"], module["module"]))
            if len(observed) == 2:
                raise RuntimeError("controlled module exception")
            return {"module": module["module"], "source_sha256": module["sha256"],
                    "exit": 0, "checks": [], "seconds": 0, "audits": {}, "output": ""}

        args = ["replay.py", "--fc", str(self.folder), "--report", str(self.report)]
        with patch.object(sys, "argv", args), patch.object(replay, "check_environment",
                return_value=("fixture", {"LEAN_PATH": ""}, "fixture", self.folder)), \
                patch.object(replay, "expose_graph_dependencies"), \
                patch.object(replay, "check_module", side_effect=check), \
                redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            exit_code = replay.main()
        record = self.load()
        self.assertNotEqual(exit_code, 0)
        self.assertEqual(len(observed), 2)
        self.assertEqual({r[0] for r in observed}, {record["run_id"]})
        self.assertNotEqual(record["run_id"], "old")
        self.assertEqual((record["status"], record["mode"], record["current_stage"]),
                         ("failed", "full", observed[1][1]))
        self.assertEqual([x["module"] for x in record["stages"]], [observed[0][1]])
        self.assertEqual(record["error"]["message"], "controlled module exception")

    def test_older_run_cannot_overwrite_a_newer_runs_report(self):
        old = {"run_id": "first", "status": "running"}
        new = {"run_id": "second", "status": "running"}
        replay.archive(old, self.report, start=True)
        replay.archive(new, self.report, start=True)
        replay.archive(dict(new, status="failed"), self.report)
        replay.archive(dict(old, status="passed"), self.report)
        self.assertEqual(self.load(), {"run_id": "second", "status": "failed"})


if __name__ == "__main__":
    unittest.main()
