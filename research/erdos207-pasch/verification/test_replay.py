"""Regression checks for per-run evidence and the axiom and import audits."""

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
SPEC = importlib.util.spec_from_file_location("erdos207_replay", PACKAGE / "replay.py")
driver = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(driver)


class ReplayTests(unittest.TestCase):
    def test_bad_checkout_leaves_previous_receipt_intact(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            prior = root / "runs/earlier/receipt.json"
            prior.parent.mkdir(parents=True)
            prior.write_text('{"status":"passed","run_id":"earlier"}')
            proc = subprocess.run([sys.executable, "-B", str(PACKAGE / "replay.py"), "--fc", "absent", "--out", "runs"],
                                  cwd=root, text=True, capture_output=True)
            self.assertEqual(proc.returncode, 1)
            fresh, = [p for p in (root / "runs").glob("*/receipt.json") if p != prior]
            state = json.loads(fresh.read_text())
            self.assertEqual((state["status"], state["current_stage"], state["stages"]), ("failed", "environment", []))
            self.assertEqual(state["run_id"], fresh.parent.name)
            self.assertIn(str(fresh), proc.stdout)
            self.assertEqual(prior.read_text(), '{"status":"passed","run_id":"earlier"}')

    def test_changed_proof_stops_before_environment(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            copy = root / "package"
            shutil.copytree(PACKAGE / "src", copy / "src")
            for filename in ("replay.py", "provenance.json"):
                shutil.copyfile(PACKAGE / filename, copy / filename)
            with (copy / "src/Erdos207Pasch.lean").open("ab") as f:
                f.write(b"\n")
            proc = subprocess.run([sys.executable, "-B", str(copy / "replay.py"), "--fc", "absent", "--out", "runs"],
                                  cwd=root, text=True, capture_output=True)
            self.assertEqual(proc.returncode, 1)
            fresh, = (root / "runs").glob("*/receipt.json")
            state = json.loads(fresh.read_text())
            self.assertEqual((state["status"], state["current_stage"], state["stages"]), ("failed", "integrity", []))
            self.assertIn("Erdos207Pasch.lean", state["error"]["message"])

    def test_partial_compiler_failure_preserves_both_stages(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            def fail_second(command, **_):
                if command[-1].endswith("/207.lean"):
                    Path(command[command.index("-o") + 1]).touch()
                    return subprocess.CompletedProcess(command, 0, "warning: declaration uses `sorry`\n")
                return subprocess.CompletedProcess(command, 23, "compiler failure fixture\n")

            with patch.object(driver.platform, "platform", return_value="test-platform"), \
                    patch.object(driver, "environment", return_value=("lean", {**os.environ,"LEAN_PATH":""}, "fixture")), \
                    patch.object(driver, "private_imports", return_value=[]), \
                    patch.object(driver.subprocess, "run", side_effect=fail_second), \
                    patch.object(sys, "argv", ["replay", "--fc", str(root), "--out", str(root / "runs")]), \
                    redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                self.assertEqual(driver.main(), 1)
            file, = (root / "runs").glob("*/receipt.json")
            state = json.loads(file.read_text())
            self.assertEqual(state["status"], "failed")
            self.assertEqual([r["exit"] for r in state["stages"]], [0, 23])
            failed = state["stages"][-1]
            self.assertEqual(state["current_stage"], failed["stage"])
            self.assertEqual(driver.digest(file.parent / failed["log"]), failed["output_sha256"])

    def test_named_axiom_subsets_and_extra_names(self):
        full = "'E207Pasch.not_H2' depends on axioms: [propext, Classical.choice, Quot.sound]"
        pair = full.replace("propext, Classical.choice, Quot.sound", "propext, Quot.sound")
        trivial = "'E207Pasch.not_H2' does not depend on any axioms"
        for line, size in [(full, 3), (pair, 2), (trivial, 0)]:
            self.assertEqual(len(driver.parse_axioms(line,["E207Pasch.not_H2"])["E207Pasch.not_H2"]), size)
        for bad in ["", full + "\n" + full, full.replace("not_H2","H2"), full.replace("Quot.sound","sorryAx"),
                    full.replace("Classical.choice","propext"), full + "\n" + full.replace("not_H2","other")]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                driver.parse_axioms(bad,["E207Pasch.not_H2"])

    def test_cached_copy_is_rejected_even_if_it_has_the_right_module_name(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build = root / "fresh"
            build.mkdir()
            fresh = build / "Erdos207Pasch.olean"
            fresh.touch()
            cached = root / fresh.name
            cached.touch()
            args = ("lean", root, {}, root / "Audit.lean", build, ["Erdos207Pasch"])
            with patch.object(driver.subprocess, "check_output", return_value=str(cached) + "\n"), self.assertRaises(ValueError):
                driver.private_imports(*args)
            with patch.object(driver.subprocess, "check_output", return_value=str(fresh) + "\n"):
                self.assertEqual(driver.private_imports(*args), ["Erdos207Pasch"])

    def test_unexpected_source_warnings_are_rejected(self):
        placeholder = "warning: declaration uses `sorry`"
        warning = ["declaration uses `sorry`"]
        self.assertEqual(driver.check_warnings(placeholder,warning), warning)
        for output, expected in [("",warning), (placeholder,[]), (placeholder + "\nwarning: new warning", warning)]:
            with self.subTest(output=output), self.assertRaises(ValueError):
                driver.check_warnings(output,expected)


if __name__ == "__main__":
    unittest.main()
