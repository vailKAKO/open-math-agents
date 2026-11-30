"""Offline checks of source integrity, proof diagnostics, and unique replay receipts."""
from contextlib import redirect_stderr, redirect_stdout
from hashlib import sha256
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
MODULE = importlib.util.spec_from_file_location('weighing_replay', PACKAGE/'replay.py')
driver = importlib.util.module_from_spec(MODULE)
MODULE.loader.exec_module(driver)


def copied_fixture(root):
    dest = root/'moved package'
    shutil.copytree(PACKAGE,dest)
    return dest


def failed_cli(package, root):
    runs = root/'runs'
    existing = set(runs.glob('*/receipt.json'))
    result = subprocess.run([sys.executable,'-B',str(package/'replay.py'),'--fc',str(root/'absent'),'--out',str(runs)],
                            cwd=root,text=True,capture_output=True)
    assert result.returncode == 1, result.stderr
    added, = set(runs.glob('*/receipt.json')) - existing
    state = json.loads(added.read_text())
    assert state['run_id'] == added.parent.name and str(added) in result.stdout
    return state


def rebuilt_manifest(root):
    paths = sorted(p for p in root.rglob('*') if p.is_file() and p.name != 'SHA256SUMS' and '__pycache__' not in p.parts)
    lines = [f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root).as_posix()}' for p in paths]
    (root/'SHA256SUMS').write_text('\n'.join(lines)+'\n')


class ReplayTests(unittest.TestCase):
    def test_tampered_digest_and_omitted_proof_row_fail(self):
        with TemporaryDirectory() as temporary:
            root=Path(temporary).resolve(); copy=copied_fixture(root); path=copy/'SHA256SUMS'
            lines=path.read_text().splitlines(); entry=next(row for row in lines if row.endswith('  src/WeighingDoubling.lean'))
            for changed,error in [(entry.replace(entry.split()[0],'0'*64),'SHA-256 mismatch'),('', 'missing required entries')]:
                path.write_text('\n'.join(changed if row==entry else row for row in lines if row!=entry or changed)+'\n')
                state=failed_cli(copy,root)
                self.assertEqual((state['status'],state['current_stage'],state['stages']),('failed','integrity',[]))
                self.assertIn(error,state['error']['message'])

    def test_missing_native_reduction_leaves_prior_receipt_intact(self):
        with TemporaryDirectory() as temporary:
            root=Path(temporary).resolve(); copy=copied_fixture(root)
            earlier=root/'runs'/'prior'/'receipt.json';earlier.parent.mkdir(parents=True)
            earlier.write_text('{"run_id":"prior","status":"passed"}')
            reducer,=(copy/'src/OMAReductions').glob('*.lean'); reducer.unlink()
            state=failed_cli(copy,root)
            self.assertEqual(state['current_stage'],'integrity')
            self.assertIn(reducer.name,state['error']['message'])
            self.assertEqual(earlier.read_text(),'{"run_id":"prior","status":"passed"}')
            self.assertEqual(failed_cli(copy,root)['current_stage'],'integrity')
            self.assertEqual(len(list((root/'runs').glob('*/receipt.json'))),3)

    def test_header_only_claim_rejects_a_rehashed_body_edit(self):
        with TemporaryDirectory() as temporary:
            root=Path(temporary).resolve(); copy=copied_fixture(root); metadata=copy/'provenance.json'
            spec=json.loads(metadata.read_text());path=copy/spec['corrected_proof'];path.write_bytes(path.read_bytes()+b'\n')
            modified=driver.sha(path.read_bytes());record_file=copy/spec['changed_documentation']['record']
            record=json.loads(record_file.read_text());record.update(corrected_sha256=modified,corrected_bytes=path.stat().st_size)
            record_file.write_text(json.dumps(record));spec['changed_documentation']['sha256']=driver.sha(record_file.read_bytes())
            next(m for m in spec['modules'] if m['file']==spec['corrected_proof']).update(sha256=modified,bytes=path.stat().st_size)
            metadata.write_text(json.dumps(spec));rebuilt_manifest(copy)
            state=failed_cli(copy,root)
            self.assertEqual(state['current_stage'],'integrity')
            self.assertIn('documented header replacement',state['error']['message'])

    def test_wrong_fc_and_mathlib_commits_fail_before_compiler_use(self):
        with TemporaryDirectory() as temporary:
            fc=Path(temporary).resolve(); correct_fc='a'*40; correct_mathlib='b'*40
            mathlib=fc/'.lake/packages/mathlib';(fc/'.git').mkdir();(mathlib/'.git').mkdir(parents=True)
            support=fc/'lean-toolchain';support.write_text('example toolchain')
            spec={'host_file_sha256':{'lean-toolchain':driver.sha(support.read_bytes())},'formal_conjectures_commit':correct_fc,'mathlib_commit':correct_mathlib}
            for a,b,expected in [('0'*40,correct_mathlib,correct_fc),(correct_fc,'0'*40,correct_mathlib)]:
                (fc/'.git/HEAD').write_text(a);(mathlib/'.git/HEAD').write_text(b)
                with self.subTest(expected=expected), self.assertRaisesRegex(ValueError,expected):
                    driver.environment(fc,spec)

    def test_cached_same_name_is_not_a_fresh_private_import(self):
        with TemporaryDirectory() as temporary:
            root=Path(temporary).resolve();build=root/'build';build.mkdir()
            fresh=build/'WeighingDoubling.olean';fresh.touch();elsewhere=root/fresh.name;elsewhere.touch()
            with self.assertRaises(ValueError):driver.private_imports(str(elsewhere),build,['WeighingDoubling'])
            self.assertEqual(driver.private_imports(str(fresh),build,['WeighingDoubling']),['WeighingDoubling'])

    def test_axioms_and_checked_dependency_names_are_exact(self):
        acceptable="'P' depends on axioms: [propext,\n Quot.sound]\n'Q' does not depend on any axioms"
        self.assertEqual(driver.parse_axioms(acceptable,['P','Q']),{'P':['propext','Quot.sound'],'Q':[]})
        for bad in [acceptable.replace('Quot.sound','sorryAx'),acceptable.replace('Quot.sound','propext'),
                    acceptable.replace("'P'","'R'"),acceptable+"\n'Q' depends on axioms: [propext]"]:
            with self.subTest(bad=bad),self.assertRaises(ValueError):driver.parse_axioms(bad,['P','Q'])
        ref={'P':{'Module':['d']}}
        self.assertEqual(driver.proof_dependencies('WEIGH_DEP P Module d',ref),{'P':{'Module':1}})
        with self.assertRaises(ValueError):driver.proof_dependencies('WEIGH_DEP P Module e',ref)

    def test_compiler_failure_is_saved_after_a_successful_first_stage(self):
        with TemporaryDirectory() as temporary:
            root=Path(temporary).resolve();first=None
            def fixture(command,**options):
                nonlocal first
                if '--deps' in command:return subprocess.CompletedProcess(command,0,str(first)+'\n' if first else '')
                if command[-1].endswith('/Wikipedia/WeighingMatrix.lean'):
                    first=Path(command[command.index('-o')+1]);first.touch()
                    text=''.join(f'WeighingMatrix.lean:{row}:8: warning: declaration uses `sorry`\n' for row in [97,107])
                    return subprocess.CompletedProcess(command,0,text)
                return subprocess.CompletedProcess(command,27,'deliberate compiler failure\n')
            argv=['replay','--fc',str(root),'--out',str(root/'runs')]
            with patch.object(driver.platform,'platform',return_value='fixture'), \
                    patch.object(driver,'environment',return_value=('lean',{**os.environ,'LEAN_PATH':''},'fixture')), \
                    patch.object(driver.subprocess,'run',side_effect=fixture),patch.object(sys,'argv',argv), \
                    redirect_stdout(io.StringIO()),redirect_stderr(io.StringIO()):
                self.assertEqual(driver.main(),1)
            receipt,=(root/'runs').glob('*/receipt.json'); state=json.loads(receipt.read_text())
            self.assertEqual(state['status'],'failed');self.assertEqual([s['exit'] for s in state['stages']],[0,27])
            self.assertEqual(state['current_stage'],state['stages'][-1]['stage'])
            for row in state['stages']:self.assertEqual(driver.sha((receipt.parent/row['log']).read_bytes()),row['log_sha256'])


if __name__=='__main__':
    unittest.main(verbosity=2)
