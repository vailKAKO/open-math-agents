"""Check failed runs and audit parsing without compiling any mathematical source."""

from contextlib import redirect_stderr, redirect_stdout
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

PACKAGE = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("mixed_fuglede_replay", PACKAGE / "replay.py")
driver = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(driver)


class ReceiptTests(unittest.TestCase):
    def test_bad_checkout_gets_new_failed_receipt(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            prior = root / "runs" / "prior" / "receipt.json"
            prior.parent.mkdir(parents=True)
            prior.write_text('{"status":"passed","run_id":"prior"}')
            run = subprocess.run([sys.executable, "-B", str(PACKAGE / "replay.py"),
                                  "--fc", str(root / "missing"), "--out", str(root / "runs")],
                                 cwd=root, capture_output=True, text=True)
            self.assertNotEqual(run.returncode, 0)
            fresh, = (p for p in (root / "runs").glob("*/receipt.json") if p != prior)
            state = json.loads(fresh.read_text())
            self.assertEqual((state["status"], state["current_stage"], state["stages"]),
                             ("failed", "environment", []))
            self.assertEqual(state["run_id"], fresh.parent.name)
            self.assertIn(str(fresh), run.stdout)
            self.assertEqual(json.loads(prior.read_text()), {"status": "passed", "run_id": "prior"})

    def test_edited_math_source_fails_before_environment(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            copy = root / "pkg"
            shutil.copytree(PACKAGE / "src", copy / "src")
            for name in ["replay.py", "provenance.json"]:
                shutil.copy2(PACKAGE / name, copy / name)
            with (copy / "src/MixedPrimeFuglede.lean").open("ab") as source:
                source.write(b"\n")
            proc = subprocess.run([sys.executable, "-B", str(copy / "replay.py"),
                                   "--fc", str(root), "--out", str(root / "runs")], capture_output=True)
            self.assertNotEqual(proc.returncode, 0)
            file, = (root / "runs").glob("*/receipt.json")
            state = json.loads(file.read_text())
            self.assertEqual((state["status"], state["current_stage"]), ("failed", "integrity"))
            self.assertIn("MixedPrimeFuglede.lean", state["error"]["message"])

    def test_late_compiler_failure_retains_partial_evidence(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            def fake_compile(command, **_):
                if command[-1].endswith("Fuglede.lean"):
                    Path(command[command.index("-o") + 1]).touch()
                    return subprocess.CompletedProcess(command, 0, "warning: declaration uses `sorry`\n" * 3, "")
                return subprocess.CompletedProcess(command, 23, "", "fixture compiler failed")

            env = {**os.environ, "LEAN_PATH": ""}
            args = ["replay", "--fc", str(root), "--out", str(root / "runs")]
            with patch.object(driver, "environment", return_value=("lean", env, "fixture")), \
                    patch.object(driver.subprocess, "run", side_effect=fake_compile), \
                    patch.object(sys, "argv", args), redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                code = driver.main()
            self.assertEqual(code, 1)
            file, = (root / "runs").glob("*/receipt.json")
            state = json.loads(file.read_text())
            self.assertEqual(state["status"], "failed")
            self.assertEqual([r["exit"] for r in state["stages"]], [0, 23])
            self.assertEqual(state["current_stage"], state["stages"][1]["stage"])
            log = file.parent / state["stages"][1]["log"]
            self.assertIn("fixture compiler failed", log.read_text())
            self.assertEqual(driver.digest(log), state["stages"][1]["output_sha256"])

    def test_missing_extra_or_unexpected_axioms_fail(self):
        good = "'Proof.x' depends on axioms: [propext, Classical.choice, Quot.sound]"
        self.assertEqual(set(driver.parse_axioms(good, ["Proof.x"])["Proof.x"]), driver.ALLOWED)
        two = good.replace("propext, Classical.choice, Quot.sound", "propext, Quot.sound")
        self.assertEqual(driver.parse_axioms(two, ["Proof.x"]), {"Proof.x": ["propext", "Quot.sound"]})
        none = "'Proof.x' does not depend on any axioms"
        self.assertEqual(driver.parse_axioms(none, ["Proof.x"]), {"Proof.x": []})
        for output in ["", good + "\n" + good, good.replace("Quot.sound", "sorryAx"),
                       good.replace("Classical.choice", "propext"),
                       good + "\n" + good.replace("Proof.x", "Proof.y")]:
            with self.subTest(output=output), self.assertRaises(ValueError):
                driver.parse_axioms(output, ["Proof.x"])

    def test_incomplete_or_duplicate_donor_closure_fails(self):
        row = "REACH theorem FugledeAudit.Module declaration"
        want = {"theorem": {"modules": 1, "tracked_constants": 1, "donor_constants": 1}}
        self.assertEqual(driver.check_dependency_report(row, want), want)
        for output in ["", row + "\n" + row, row.replace("FugledeAudit.Module", "Mathlib.Other")]:
            with self.subTest(output=output), self.assertRaises(ValueError):
                driver.check_dependency_report(output, want)


if __name__ == "__main__":
    unittest.main()
