"""Check failure reporting and the source inventory without starting Lean."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stderr, redirect_stdout
import gzip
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

    def test_module_exception_preserves_the_failure_and_module_name(self):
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
            self.assertEqual(row["error"], {"type": "RuntimeError", "message": "injected module failure"})

    def test_missing_final_control_cannot_pass_inventory_validation(self):
        provenance = json.loads((replay.PACKAGE / "provenance.json").read_text())
        provenance["modules"].pop()
        with self.assertRaisesRegex(ValueError, "all eight pinned modules"):
            replay.validate_sources(provenance)


    def test_a_changed_pnt_dependency_fails_the_full_donor_comparison(self):
        archive = replay.PACKAGE / "verification/donor-graph.json.gz"
        reference = json.loads(gzip.decompress(archive.read_bytes()))
        reference["OMAPNT.tendsto_primeCounting_div"].append("ChangedDependency")
        output = "\n".join("PNT_DEP " + json.dumps({"decl": name, "uses": uses})
                           for name, uses in reference.items())
        with self.assertRaisesRegex(ValueError, "differs from the complete donor"):
            replay.check_graph(output)

    def test_failed_compiler_log_is_written_and_hashed(self):
        with TemporaryDirectory() as temp:
            run = Path(temp)
            (run / "logs").mkdir()
            module = json.loads((replay.PACKAGE / "provenance.json").read_text())["modules"][0]
            responses = [subprocess.CompletedProcess([], 0, ""),
                         subprocess.CompletedProcess([], 2, "injected compiler diagnostic\n")]
            with patch.object(replay.subprocess, "run", side_effect=responses):
                row = replay.check_module(module, run / "build", run / "fc", "lean", {}, run)
            self.assertEqual(row["exit"], 2)
            self.assertIn("Lean did not complete the module", row["checks"])
            self.assertEqual((run / row["log"]).read_text(), "injected compiler diagnostic\n")
            self.assertEqual(row["log_sha256"], replay.digest(run / row["log"]))


if __name__ == "__main__":
    unittest.main()
