"""Exercise input identity, negative witness controls and failure-receipt isolation."""
import copy
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

PACKAGE = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location('periodic_replay', PACKAGE/'replay.py')
replay = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(replay)
EXPECTED = json.loads((PACKAGE/'verification/independent/expectations.json').read_bytes())
GRAPH = (PACKAGE/'verification/independent/declaration-audit.log').read_text()


class ReplayTests(unittest.TestCase):
    def test_relocated_failures_leave_prior_success_intact(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            pkg = root/'periodic proof with spaces'
            shutil.copytree(PACKAGE, pkg, ignore=shutil.ignore_patterns('reference-run', '__pycache__'))
            out = root/'replay outputs'
            old = out/'existing-success'/'receipt.json'
            old.parent.mkdir(parents=True)
            sentinel = b'{"status":"passed","run_id":"existing-success"}\n'
            old.write_bytes(sentinel)
            bad_fc = root/'bad checkout'
            (bad_fc/'.git').mkdir(parents=True)
            (bad_fc/'.git/HEAD').write_text('0'*40+'\n')
            command = [sys.executable,'-B','-I',pkg/'replay.py','--fc',bad_fc,'--out',out]
            tests = [('environment','Wrong Formal Conjectures revision'), ('integrity','SHA-256 mismatch'),
                     ('integrity','Lean source inventory'), ('integrity','ordinary local file')]
            proof = pkg/'src/PeriodicFuglede.lean'
            original = proof.read_bytes()
            archived = root/'same source.lean'
            archived.write_bytes(original)
            for i,(stage, message) in enumerate(tests):
                prior = set(out.iterdir())
                if i == 1:
                    proof.write_bytes(original+b'\n')
                if i == 2:
                    proof.unlink()
                if i == 3:
                    proof.symlink_to(archived)
                result = subprocess.run(command, cwd=root, capture_output=True, text=True)
                self.assertEqual(result.returncode, 1)
                run, = set(out.iterdir())-prior
                receipt = json.loads((run/'receipt.json').read_bytes())
                self.assertEqual((receipt['status'],receipt['stage']), ('failed',stage))
                self.assertIn(message,receipt['error']['message'])
                self.assertEqual(old.read_bytes(),sentinel)

    def test_exact_object_path_required_when_bytes_match(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            private, cached = [root/d/'CyclicFibers.olean' for d in ('private','external')]
            for file in (private,cached):
                file.parent.mkdir(); file.write_bytes(b'same object')
            replay.check_dependencies(str(private),root,{'CyclicFibers':private})
            with self.assertRaisesRegex(ValueError,'different direct import object'):
                replay.check_dependencies(str(cached),root,{'CyclicFibers':private})

    def test_multiline_and_smaller_axiom_set(self):
        text = "'a' depends on axioms: [propext,\n Quot.sound]\n'b' does not depend on any axioms\n"
        expected = {'a':['Quot.sound','propext'],'b':[]}
        self.assertEqual(replay.check_axioms(text,expected),expected)
        for wrong in (text.replace('Quot.sound','sorryAx'),text.split("'b'")[0],text+text):
            with self.assertRaises(ValueError):
                replay.check_axioms(wrong,expected)

    def test_generated_declarations_and_conditional_routes(self):
        result = replay.check_graph(GRAPH,EXPECTED)
        self.assertEqual(result['declarations'],90)
        self.assertEqual(sum(r['uses_prior_commonAt'] for r in result['routes'].values()),2)
        bad = next(l for l in GRAPH.splitlines() if l.startswith('AX ') and '._' in l)
        with self.assertRaisesRegex(ValueError,'declaration audit'):
            replay.check_graph(GRAPH.replace(bad+'\n','',1),EXPECTED)
        reach = next(l for l in GRAPH.splitlines() if l.startswith('REACH ') and l.endswith(' false'))
        with self.assertRaisesRegex(ValueError,'dependency routes'):
            replay.check_graph(GRAPH.replace(reach,reach[:-5]+'true'),EXPECTED)
        with self.assertRaisesRegex(ValueError,'placeholder control'):
            replay.check_graph(GRAPH.replace('sorryAx, ',''),EXPECTED)

    def test_missing_frequency_is_a_real_countercontrol(self):
        ref = json.loads((PACKAGE/'verification/independent/finite-controls.json').read_bytes())
        self.assertEqual(replay.finite_result(json.dumps(ref),ref),ref)
        for name in ('missing_frequency','single_witness'):
            obj = copy.deepcopy(ref)
            if name == 'missing_frequency':
                obj['without_periodicity']['K'].append(18)
            else:
                obj['exhaustive_fixed_K']['compatible_W'].pop()
            with self.assertRaises(ValueError):
                replay.finite_result(json.dumps(obj),obj)


if __name__ == '__main__':
    unittest.main(verbosity=2)
