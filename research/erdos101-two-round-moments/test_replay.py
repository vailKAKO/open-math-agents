"""Failure and isolation controls for the portable driver. Uses temporary files only."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
import replay


class DriverTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name).resolve()

    def test_strict_inventory_includes_hidden_files_and_empty_dirs(self):
        (self.base/'part').mkdir()
        (self.base/'part/source').write_bytes(b'lean')
        expected = {'part/source'}
        replay.check_tree(self.base, expected)
        for name, directory in [('.DS_Store', False), ('extra', True)]:
            with self.subTest(name=name):
                p = self.base/name
                p.mkdir() if directory else p.write_bytes(b'')
                with self.assertRaises(ValueError):
                    replay.check_tree(self.base, expected)
                p.rmdir() if directory else p.unlink()
        (self.base/'part/source').unlink()
        with self.assertRaisesRegex(ValueError, 'missing'):
            replay.check_tree(self.base, expected)

    def test_symlinks_cannot_supply_a_sealed_file_or_directory(self):
        p = self.base/'file'
        p.symlink_to(self.base/'unavailable')
        with self.assertRaisesRegex(ValueError, 'link'):
            replay.check_tree(self.base, {'file'})
        p.unlink()
        p.symlink_to(self.base, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, 'link'):
            replay.check_tree(self.base, {'file/source'})

    def test_manifest_catches_tampering_omissions_duplicates_and_traversal(self):
        root = self.base
        (root/'a').write_bytes(b'a')
        (root/'b').write_bytes(b'b')
        good = [f'{v}  {k}\n' for k,v in replay.hashtree(root, {'a','b'}).items()]
        lock = root/'lock'
        lock.write_text(''.join(good))
        replay.check_manifest(root, 'lock', {'a','b'})
        for lines in [good[:1], good+good[:1], [good[0].replace('  a','  ../a'),good[1]],
                      [good[0].upper(),good[1]], [good[0].replace('  ',' '), good[1]]]:
            with self.subTest(lines=lines):
                lock.write_text(''.join(lines))
                with self.assertRaises(ValueError):
                    replay.check_manifest(root, 'lock', {'a','b'})
        lock.write_text(''.join(good))
        (root/'a').write_bytes(b'c')
        with self.assertRaisesRegex(ValueError,'digest mismatch'):
            replay.check_manifest(root, 'lock', {'a','b'})

    def test_conditional_parent_resolves_only_to_its_fresh_object(self):
        lib, cache = self.base/'new', self.base/'cache'
        rel = replay.CHAIN[-1].replace('.','/')+'.olean'
        for r in (lib, cache):
            (r/rel).parent.mkdir(parents=True)
            (r/rel).touch()
        self.assertEqual(set(replay.check_dependencies('NativeInterface',[str(lib/rel)],lib,[cache])),
                         {replay.CHAIN[-1]})
        for lines in ([str(cache/rel)], [], [str(lib/rel), str(cache/rel)]):
            with self.assertRaises(ValueError):
                replay.check_dependencies('NativeInterface',lines,lib,[cache])
        (lib/rel).unlink()
        (lib/rel).symlink_to(cache/rel)
        with self.assertRaisesRegex(ValueError, 'shared'):
            replay.check_dependencies('NativeInterface',[str(lib/rel)],lib,[cache])

    def test_output_is_new_and_outside_both_inputs(self):
        protected = [self.base/'package', self.base/'fc']
        for root in protected:
            root.mkdir()
            with self.assertRaisesRegex(ValueError,'protected'):
                replay.reserve_output(root/'new',protected)
        trial = replay.reserve_output(self.base/'fresh output',protected)
        (trial/'replay.json').write_text('old evidence')
        with self.assertRaises(FileExistsError):
            replay.reserve_output(trial,protected)
        self.assertEqual((trial/'replay.json').read_text(),'old evidence')
        link = self.base/'dangling'
        link.symlink_to(self.base/'elsewhere')
        with self.assertRaisesRegex(ValueError,'link'):
            replay.reserve_output(link,protected)

    def test_modified_donor_is_detected_even_without_inventory(self):
        root = self.base
        for m in ['AnchorOverlap',replay.CHAIN[-2],replay.CAPACITY]:
            path = replay.source_name(m)
            (root/path).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(replay.ROOT/path, root/path)
        self.assertEqual(len(replay.donor_bytes(root)), 2)
        file = root/replay.source_name('AnchorOverlap')
        data = file.read_bytes()
        file.write_bytes(data.replace(b'  have ha_not : a',b'  have ha_not  : a',1))
        with self.assertRaisesRegex(ValueError,'donor declaration bytes'):
            replay.donor_bytes(root)

    def test_environment_mismatch_precedes_any_compiler_call(self):
        (self.base/'lean-toolchain').write_text('wrong')
        pins = {'environment_files':{'lean-toolchain':hashlib.sha256(b'expected').hexdigest()}}
        with patch('subprocess.check_output') as proc:
            with self.assertRaisesRegex(ValueError,'environment differs'):
                replay.check_environment(self.base,pins)
            proc.assert_not_called()

    def test_compiler_failure_preserves_log_without_passing_receipt(self):
        root, fc, out = [self.base/s for s in ('package','fc','output')]
        for d in (root,fc,out):
            d.mkdir()
        (root/'INPUTS.sha256').write_text('')
        cache = fc/'.lake/build/lib/lean'
        (cache/'FormalConjecturesForMathlib/Geometry').mkdir(parents=True)
        result = lambda code, msg: subprocess.CompletedProcess([],code,stdout=msg)
        with patch.object(replay,'check_environment',return_value=(self.base,{},[cache],'test compiler')), \
             patch('subprocess.run',side_effect=[result(0,'unit controls\n'),result(0,'{}'),
                                                result(0,''),result(1,'forced compiler error')]):
            with self.assertRaisesRegex(ValueError,'forced compiler error'):
                replay.run(root,fc,out,{})
        self.assertIn('forced compiler error',(out/'compiler.log').read_text())
        self.assertFalse((out/'replay.json').exists())
        self.assertFalse((out/'kernel.json').exists())

    def test_first_receipt_accepts_exact_source_only_tree(self):
        root = self.base
        for name in replay.INPUTS:
            (root/name).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(replay.ROOT/name, root/name)
        (root/'INPUTS.sha256').write_text(''.join(f'{v}  {k}\n' for k,v in replay.hashtree(root,replay.INPUTS).items()))
        replay.verify(root, first=True)
        with self.assertRaises(ValueError):
            replay.verify(root)
        (root/'evidence').mkdir()
        (root/'evidence/replay.json').write_text(json.dumps({'status':'passed'}))
        with self.assertRaises(ValueError):
            replay.verify(root, first=True)


if __name__ == '__main__':
    unittest.main(verbosity=2)
