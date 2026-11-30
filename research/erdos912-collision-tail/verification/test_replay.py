"""Run with python3 -B verification/test_replay.py. No Lean installation is needed."""

from contextlib import redirect_stderr, redirect_stdout
import gzip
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
MODULE = importlib.util.spec_from_file_location('collision_replay', PACKAGE / 'replay.py')
replay = importlib.util.module_from_spec(MODULE)
MODULE.loader.exec_module(replay)


class ReplayTests(unittest.TestCase):
    def test_failed_reruns_keep_each_receipt_and_prior_success(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            base = root / 'output with spaces'
            prior = base / 'earlier' / 'receipt.json'
            prior.parent.mkdir(parents=True)
            prior.write_text('{"run_id":"earlier","status":"passed"}')
            seen = set()
            for _ in range(2):
                command = [sys.executable, '-B', str(PACKAGE / 'replay.py'), '--out', str(base), '--fc', 'missing checkout']
                proc = subprocess.run(command, cwd=root, text=True, capture_output=True)
                self.assertEqual(proc.returncode, 1)
                new, = set(base.glob('*/receipt.json')) - {prior} - seen
                seen.add(new)
                state = json.loads(new.read_text())
                self.assertEqual((state['status'], state['current_stage'], state['stages']), ('failed', 'environment', []))
                self.assertEqual(state['run_id'], new.parent.name)
                self.assertIn(str(new), proc.stdout)
            self.assertEqual(prior.read_text(), '{"run_id":"earlier","status":"passed"}')

    def test_changed_pnt_crlf_fails_before_any_compilation(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            package = root / 'relocated study'
            shutil.copytree(PACKAGE / 'src', package / 'src')
            for file in ['provenance.json', 'replay.py']:
                shutil.copyfile(PACKAGE / file, package / file)
            path = package / 'src/PrimeNumberTheoremDonor.lean'
            data = path.read_bytes()
            self.assertGreater(data.count(b'\r\n'), 1000)
            path.write_bytes(data.replace(b'\r\n', b'\n'))
            proc = subprocess.run([sys.executable, '-B', str(package / 'replay.py'), '--fc', '.', '--out', 'runs'],
                                  cwd=root, text=True, capture_output=True)
            self.assertEqual(proc.returncode, 1)
            receipt, = (root / 'runs').glob('*/receipt.json')
            state = json.loads(receipt.read_text())
            self.assertEqual((state['status'], state['current_stage'], state['stages']), ('failed', 'integrity', []))
            self.assertIn('PrimeNumberTheoremDonor.lean', state['error']['message'])

    def test_process_failure_preserves_completed_and_failed_stage_logs(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            first_obj = None
            def two_compiles(command, **_):
                nonlocal first_obj
                if '--deps' in command:
                    return subprocess.CompletedProcess(command, 0, str(first_obj) + '\n' if first_obj else '')
                if command[-1].endswith('/912.lean'):
                    first_obj = Path(command[command.index('-o') + 1])
                    first_obj.touch()
                    notices = ''.join(f'FC:{line}:8: warning: declaration uses `sorry`\n'
                                      for line in [41, 50, 57])
                    return subprocess.CompletedProcess(command, 0, notices)
                return subprocess.CompletedProcess(command, 23, 'deliberate second-stage failure\n')
            argv = ['replay', '--fc', str(root), '--out', str(root / 'runs')]
            with patch.object(replay.platform, 'platform', return_value='fixture'), \
                    patch.object(replay, 'environment', return_value=('lean', {**os.environ, 'LEAN_PATH': ''}, 'fixture')), \
                    patch.object(replay.subprocess, 'run', side_effect=two_compiles), \
                    patch.object(sys, 'argv', argv), redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                self.assertEqual(replay.main(), 1)
            receipt, = (root / 'runs').glob('*/receipt.json')
            state = json.loads(receipt.read_text())
            self.assertEqual([stage['exit'] for stage in state['stages']], [0, 23])
            self.assertEqual(state['status'], 'failed')
            self.assertEqual(state['current_stage'], state['stages'][-1]['stage'])
            for stage in state['stages']:
                self.assertEqual(stage['log_sha256'], replay.sha((receipt.parent / stage['log']).read_bytes()))

    def test_multiline_axioms_require_exact_names_and_allowed_subset(self):
        names = ['T', 'Q', 'P']
        sample = "'T' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'Q' depends on axioms: [propext]\n'P' does not depend on any axioms"
        self.assertEqual(replay.parse_axioms(sample, names), {'T':['propext','Classical.choice','Quot.sound'], 'Q':['propext'], 'P':[]})
        for bad in [sample.replace('Classical.choice','sorryAx'), sample.replace('Quot.sound','propext'), sample.replace("'Q'", "'R'"),
                    sample.replace("'P' does not depend on any axioms", ''), sample + "\n'Q' depends on axioms: [propext]",
                    sample + "\n'X' does not depend on any axioms"]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                replay.parse_axioms(bad, names)

    def test_import_resolver_rejects_a_cached_same_name_module(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build = root / 'fresh files'
            obj = build / 'TailAsymptotic.olean'
            obj.parent.mkdir()
            obj.touch()
            cached = root / 'TailAsymptotic.olean'
            cached.touch()
            with self.assertRaises(ValueError):
                replay.private_imports(str(cached), build, ['TailAsymptotic'])
            self.assertEqual(replay.private_imports(str(obj), build, ['TailAsymptotic']), ['TailAsymptotic'])

    def test_graph_compares_each_edge_and_requires_reachability(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            spec = {'file':'ref.gz','root':'A','marker':'TEST','declarations':2,'outgoing_references':2,'internal_references':1}
            def input_rows(rows):
                return '\n'.join('TEST ' + json.dumps({'decl': k, 'uses': v}) for k, v in rows.items())
            good = {'A':['B'], 'B':['external']}
            path = root / 'ref.gz'
            path.write_bytes(gzip.compress(json.dumps(good).encode()))
            with patch.object(replay, 'PACKAGE', root):
                self.assertEqual(replay.graph_rows(input_rows(good), spec), good)
                wrong = {'A':['B'], 'B':['wrong-external']}
                with self.assertRaises(ValueError):
                    replay.graph_rows(input_rows(wrong), spec)
                with self.assertRaises(ValueError):
                    replay.graph_rows(input_rows(good) + '\n' + input_rows({'A':['B']}), spec)
                unreachable = {'A':['external'], 'B':['B']}
                path.write_bytes(gzip.compress(json.dumps(unreachable).encode()))
                with self.assertRaises(ValueError):
                    replay.graph_rows(input_rows(unreachable), spec)

    def test_reference_diagnostics_check_both_message_and_location(self):
        m = {'module':'original','warnings_count':1,'warning_fingerprint':replay.sha(b'41:8: declaration uses `sorry`')}
        msg = 'path/FC.lean:41:8: warning: declaration uses `sorry`'
        self.assertEqual(replay.check_warnings(msg, m), 1)
        for bad in ['', msg.replace('41:8','42:8'), msg.replace('sorry','new'), msg + '\n' + msg]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                replay.check_warnings(bad, m)

    def test_detached_and_worktree_checkout_pins(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            path = root / 'worktree'
            path.mkdir()
            common = root / 'main metadata'
            gitdir = common / 'worktrees' / 'one'
            gitdir.mkdir(parents=True)
            (path / '.git').write_text('gitdir: ' + str(gitdir))
            (gitdir / 'commondir').write_text('../..\n')
            commit = 'a' * 40
            (gitdir / 'HEAD').write_text(commit)
            self.assertEqual(replay.checkout_head(path), commit)
            (gitdir / 'HEAD').write_text('ref: refs/heads/portable\n')
            (common / 'packed-refs').write_text(commit + ' refs/heads/portable\n')
            self.assertEqual(replay.checkout_head(path), commit)


if __name__ == '__main__':
    unittest.main(verbosity=2)
