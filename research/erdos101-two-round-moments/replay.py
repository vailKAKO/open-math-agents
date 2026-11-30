#!/usr/bin/env python3
"""Rebuild the pinned Erdős 101 supporting checkpoint in an empty local overlay."""
import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parent
GEOMETRY = 'FormalConjecturesForMathlib.Geometry.2d'
ORIGINAL = 'FormalConjectures.ErdosProblems.101'
FIRST = 'OMAReductions.R_Erdos101_erdos_101_R3'
CHAIN = [FIRST]
for step in ('R2', 'R3', 'R2', 'R1', 'R2', 'R1', 'R1'):
    CHAIN.append(CHAIN[-1] + '_H2_' + step)
CAPACITY = FIRST + '_H2_R10'
SUPPORT = ['TwoRoundMoments', 'AnchorOverlap', 'NativeMomentConsumer', 'NativeInterface']
MODULES = [GEOMETRY, ORIGINAL, *CHAIN, CAPACITY, *SUPPORT, 'ReviewInterface', 'KernelAudit']
VERTEX = 'Erdos101TwoRound.native_star_failure'
PARENT = 'Erdos101TwoRoundProbe.native_consumer'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
OUTPUTS = {'compiler.log', 'kernel.json', 'replay.json'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def source_name(module):
    return 'src/' + module.replace('.', '/') + '.lean'


INPUTS = {'README.md', 'LICENSE', 'NOTICE', 'pins.json', 'replay.py', 'test_replay.py', 'controls.py',
          *(source_name(m) for m in MODULES)}
EVIDENCE = {'evidence/' + name for name in OUTPUTS}
DELIVERY = INPUTS | EVIDENCE | {'INPUTS.sha256'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_json(file, value):
    file.write_text(json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')


def hashtree(root, expected):
    return {s: digest((root / s).read_bytes()) for s in sorted(expected)}


def check_tree(root, expected):
    directories = {str(p) for name in expected for p in Path(name).parents} - {'.'}
    files, dirs = set(), set()
    def visit(parent):
        for entry in parent.iterdir():
            path = entry.relative_to(root).as_posix()
            mode = entry.lstat().st_mode
            if stat.S_ISDIR(mode):
                require(path in directories, f'unexpected directory {path}')
                dirs.add(path)
                visit(entry)
            elif stat.S_ISREG(mode):
                files.add(path)
            else:
                raise ValueError(f'link or special file in package: {path}')
    visit(root)
    require(files == expected and dirs == directories,
            f'package inventory mismatch: missing {sorted(expected-files)}, extra {sorted(files-expected)}')


def check_manifest(root, name, expected):
    entries = {}
    for line in (root/name).read_text(encoding='ascii').splitlines():
        match = re.fullmatch(r'([0-9a-f]{64})  ([a-zA-Z0-9_./-]+)', line)
        require(match is not None, f'malformed entry in {name}')
        value, path = match.groups()
        require(path in expected and path not in entries, f'unexpected or repeated entry in {name}: {path}')
        entries[path] = value
    require(entries.keys() == expected, f'incomplete {name}')
    for path, value in entries.items():
        require(digest((root/path).read_bytes()) == value, f'{name} digest mismatch: {path}')


def donor_bytes(root):
    proof = (root/source_name('AnchorOverlap')).read_bytes()
    specs = [(CHAIN[-2], b'private lemma line_eq_of_mem_mem', b''),
             (CAPACITY, b'theorem secant_nonanchor_le_two', b'private ')]
    result = []
    for mod, name, added in specs:
        original = (root/source_name(mod)).read_bytes()
        marker = b'\n' + name + b' '
        require(original.count(marker) == 1, 'missing or duplicate donor declaration')
        start = original.index(marker) + 1
        block = original[start:original.index(b'\n\n', start)+2]
        require(proof.count(b'\n' + added + block) == 1, 'donor declaration bytes differ: ' + mod)
        tail = block[len(name):]
        result.append({'declaration': name.decode().split()[-1], 'module':mod,
                       'whole_declaration_bytes':len(block), 'whole_declaration_sha256':digest(block),
                       'signature_and_proof_bytes':len(tail), 'signature_and_proof_sha256':digest(tail),
                       'added_modifier':added.decode().strip()})
    return result


def verify(root, first=False):
    expected = INPUTS | {'INPUTS.sha256'} if first else DELIVERY | {'SHA256SUMS'}
    check_tree(root, expected)
    check_manifest(root, 'INPUTS.sha256', INPUTS)
    pins = json.loads((root/'pins.json').read_text())
    names = {source_name(m) for m in MODULES[:-2]} | {'LICENSE', 'NOTICE'}
    require(set(pins['sources']) == names, 'source provenance inventory mismatch')
    for path, pin in pins['sources'].items():
        data = (root/path).read_bytes()
        require(len(data) == pin['bytes'] and digest(data) == pin['sha256'], f'source pin mismatch: {path}')
        if 'blob' in pin:
            blob = b'blob ' + str(len(data)).encode() + b'\0' + data
            require(hashlib.sha1(blob).hexdigest() == pin['blob'], f'upstream blob mismatch: {path}')
    donor_bytes(root)
    if not first:
        check_manifest(root, 'SHA256SUMS', DELIVERY)
        evidence = root/'evidence'
        receipt = json.loads((evidence/'replay.json').read_text())
        require(receipt['status'] == 'passed' and receipt['input_manifest_sha256'] ==
                digest((root/'INPUTS.sha256').read_bytes()), 'reference receipt does not bind this input')
        builds = receipt['builds']
        require([b['module'] for b in builds] == MODULES, 'incomplete reference build')
        for b in builds:
            require(b['exit'] == 0 and b['source_sha256'] == digest((root/source_name(b['module'])).read_bytes()),
                    'reference compile result or hash')
        for name in ('compiler.log', 'kernel.json'):
            require(receipt['output_sha256'][name] == digest((evidence/name).read_bytes()), f'reference {name}')
        summary = audit_summary(json.loads((evidence/'kernel.json').read_text()))
        require(summary == receipt['kernel'], 'reference census mismatch')
    return pins


def check_environment(fc, pins):
    for path, h in pins['environment_files'].items():
        require(digest((fc/path).read_bytes()) == h, f'prepared environment differs: {path}')
    manifest = json.loads((fc/'lake-manifest.json').read_text())
    packages = manifest['packages']
    require(next(p['rev'] for p in packages if p['name'] == 'mathlib') == pins['mathlib'], 'Mathlib revision')
    lean = shutil.which('lean')
    if lean is None:
        lean = str(Path.home()/'.elan/bin/lean')
    env = {k:v for k,v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_')) and k != 'ELAN_TOOLCHAIN'}
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    version = subprocess.check_output([lean, '--version'], cwd=fc, env=env, text=True).strip()
    require(f'version {pins["lean_version"]},' in version and f'commit {pins["lean_commit"]},' in version,
            'compiler version or commit differs')
    prefix = Path(subprocess.check_output([lean, '--print-prefix'], cwd=fc, env=env, text=True).strip()).resolve()
    common = fc/'.lake/build/lib/lean'
    pkgroots = [fc/manifest['packagesDir']/p['name']/'.lake/build/lib/lean' for p in packages]
    require((common/'FormalConjecturesUtil.olean').is_file(), 'build FormalConjecturesUtil in the prepared environment')
    require(any((p/'Mathlib.olean').is_file() for p in pkgroots), 'missing Mathlib build')
    return prefix, env, [*(p for p in reversed(pkgroots) if p.is_dir()), common, prefix/'lib/lean'], version


def expose_library(lib, common):
    # Lean picks the first directory for a top-level namespace. The rebuilt 2d and
    # its cached library siblings must therefore be visible under the same root.
    for part, owned in [('FormalConjecturesForMathlib', 'Geometry'), ('FormalConjecturesForMathlib/Geometry', '2d')]:
        target = lib/part
        target.mkdir(parents=True, exist_ok=True)
        for p in (common/part).iterdir():
            if p.name.split('.')[0] != owned:
                (target/p.name).symlink_to(p, target_is_directory=p.is_dir())
    for p in common.glob('FormalConjecturesForMathlib.*'):
        if p.is_file():
            (lib/p.name).symlink_to(p)


def project_imports(module):
    if module in CHAIN:
        i = CHAIN.index(module)
        return [CHAIN[i-1] if i else ORIGINAL]
    return {
        CAPACITY:[FIRST], 'AnchorOverlap':[CHAIN[-1]], 'NativeInterface':[CHAIN[-1]],
        'NativeMomentConsumer':['AnchorOverlap','TwoRoundMoments'],
        'ReviewInterface':['NativeMomentConsumer','NativeInterface'],
        'KernelAudit':['ReviewInterface', CAPACITY, ORIGINAL, GEOMETRY],
    }.get(module, [])


def check_dependencies(module, lines, lib, cache_roots):
    required = set(project_imports(module))
    resolved = {}
    bypath = {m.replace('.','/')+'.olean':m for m in MODULES}
    for raw in lines:
        p = Path(raw)
        require(p.is_absolute() and p.is_file(), f'unresolved import for {module}: {p.name}')
        matched = next((r for r in [lib, *cache_roots] if p.is_relative_to(r)), None)
        require(matched is not None, f'unpinned import path: {p}')
        relative = p.relative_to(matched).as_posix()
        if relative in bypath:
            m = bypath[relative]
            require(matched == lib and p.resolve() == p and m in required, f'shared or unexpected proof dependency: {m}')
            resolved[m] = 'overlay/' + relative
        else:
            require(not relative.startswith(('OMAReductions/','OMAStatements/','FormalConjectures/ErdosProblems/')),
                    f'unscheduled project import: {relative}')
            require(any(p.resolve().is_relative_to(r.resolve()) for r in cache_roots),
                    f'unpinned library dependency: {relative}')
    require(set(resolved) == required, f'missing staged dependency in {module}: {sorted(required-resolved.keys())}')
    return resolved


def audit_summary(records):
    def rows(label):
        return [r for r in records if r['record'] == label]
    modules = rows('module')
    norm = lambda s:s.replace('«','').replace('»','')
    require(len(modules) == len(MODULES)-1 and {norm(r['name']) for r in modules} == set(MODULES[:-1]),
            'incomplete mathematical module census')
    for module in modules:
        require(module['object'] == 'overlay/'+norm(module['name']).replace('.', '/')+'.olean',
                'kernel audit resolved a different object')
    constants = rows('constant')
    by_name = {r['name']:r for r in constants}
    require(len(by_name) == len(constants), 'duplicate kernel name')
    counts = Counter(r['module'] for r in constants)
    require(counts == {r['name']:r['count'] for r in modules}, 'missing kernel constants')
    for r in constants:
        ax = set(r['axioms'])
        if r['name'] == 'Erdos101.erdos_101':
            require('sorryAx' in ax, 'catalogue placeholder missing')
            ax = ax - {'sorryAx'}
        require(ax <= AXIOMS, f'unapproved transitive axiom at {r["name"]}')
    require('Erdos101.erdos_101' in by_name, 'original declaration missing')
    graphs = {r['root']:set(r['project']) for r in rows('closure')}
    require(set(graphs) == {VERTEX, PARENT,'TwoRoundReview.from_native_inputs','TwoRoundReview.read_recovery_field'},
            'missing consumer graph')
    final = 'OMA.' + CHAIN[-1].split('.')[-1]
    for root, reported in graphs.items():
        found, todo = set(), [root]
        while todo:
            name = todo.pop()
            if name not in by_name or name in found:
                continue
            found.add(name)
            todo.extend(by_name[name]['dependencies'])
        require(found == reported and 'Erdos101.erdos_101' not in found, 'dependency closure disagrees: '+root)
    premises = {final+'.H1', final+'.H2', final+'.main'}
    require(premises <= graphs[PARENT] and not premises & graphs[VERTEX], 'conditional parent boundary')
    require(VERTEX in graphs['TwoRoundReview.from_native_inputs'], 'native probe disconnected')
    donors = rows('donor')
    require(len(donors) == len({r['copy'] for r in donors}) == len({r['donor'] for r in donors}) == 7
            and all(r['same_except_bound_variable_names'] for r in donors), 'incomplete retained proof comparison')
    instances = {r['name'].split('.')[-1]:r for r in rows('instances')}
    require(set(instances) == {'mean_weight','mean_weight_mul','mean_square_deviation','mean_failure_le'} and
            all(v['function_enumeration'] and v['intersection'] == (k!='mean_weight') for k,v in instances.items()),
            'missing instance check')
    return {'mathematical_modules':len(modules), 'constants':len(constants),
            'private_names':sum(r['private'] for r in constants), 'metadata_only':sum(len(r['extra_metadata']) for r in modules),
            'support_constants':sum(counts[m] for m in SUPPORT), 'donor_pairs':len(donors),
            'closure_sizes':{k:len(v) for k,v in graphs.items()}, 'catalogue_placeholder':'Erdos101.erdos_101',
            'vertex_axioms':by_name[VERTEX]['axioms'], 'parent_axioms':by_name[PARENT]['axioms']}


def reserve_output(output, protected):
    require(not output.is_symlink(), 'output path is a link')
    out = output.resolve()
    require(all(not out.is_relative_to(p.resolve()) for p in protected), 'output inside a protected input')
    out.mkdir(parents=True, exist_ok=False)
    return out


def run(root, fc, out, pins):
    input_seal = digest((root/'INPUTS.sha256').read_bytes())
    started = datetime.now(timezone.utc).isoformat()
    clock = monotonic()
    prefix, env, caches, version = check_environment(fc, pins)
    lean = str(prefix/'bin/lean')
    builds = []
    records = []
    with TemporaryDirectory(dir=out, prefix='build-') as tmp, (out/'compiler.log').open('x', encoding='utf-8') as log:
        work = Path(tmp)
        lib = work/'lib'
        expose_library(lib, fc/'.lake/build/lib/lean')
        env['LEAN_PATH'] = os.pathsep.join(map(str, [lib, *caches]))
        def portable(s):
            for original, token in ((str(root)+'/',''), (str(work),'<build>'), (str(fc),'<fc>'), (str(prefix),'<toolchain>')):
                s = s.replace(original, token)
            return s
        def command(args, cwd=work):
            result = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                log.write(portable(result.stdout))
                raise ValueError(f'{Path(str(args[0])).name} exited {result.returncode}: {portable(result.stdout[-1800:])}')
            return result.stdout
        log.write(version+'\n')
        test_output = command([sys.executable,'-B',str(root/'test_replay.py')])
        log.write(test_output)
        controls = json.loads(command([sys.executable,'-B',str(root/'controls.py')]))
        for module in MODULES:
            file = root/source_name(module)
            local = check_dependencies(module, command([lean,'--deps',str(file)]).splitlines(), lib, caches)
            obj = lib/(module.replace('.','/')+'.olean')
            obj.parent.mkdir(parents=True, exist_ok=True)
            require(not obj.exists() and not obj.is_symlink(), 'stale build product')
            options = ['-DwarningAsError=true'] if module in SUPPORT+['ReviewInterface','KernelAudit'] else []
            begin = monotonic()
            output = command([lean,'--root='+str(root/'src'),*options,'-o',str(obj),str(file)])
            seconds = round(monotonic()-begin, 3)
            require(obj.is_file() and not obj.is_symlink(), 'missing build product')
            log.write(f'\n{module} exit=0 seconds={seconds}\n')
            for line in output.splitlines():
                if module == 'KernelAudit' and line.startswith('E101 '):
                    records.append(json.loads(line[5:]))
                else:
                    log.write(portable(line)+'\n')
            log.flush()
            objects = {p.name:digest(p.read_bytes()) for p in sorted(obj.parent.glob(obj.name+'*'))}
            builds.append({'module':module, 'source_sha256':digest(file.read_bytes()), 'object_sha256':objects,
                           'staged_direct_imports':local,
                           'exit':0, 'seconds':seconds,'warnings_as_errors':bool(options)})
            print(f'[{len(builds)}/{len(MODULES)}] {module} ({seconds}s)',flush=True)
        summary = audit_summary(records)
        log.write('\nKernel census: '+json.dumps(summary, ensure_ascii=False, sort_keys=True)+'\n')
    check_manifest(root, 'INPUTS.sha256', INPUTS)
    require(digest((root/'INPUTS.sha256').read_bytes()) == input_seal, 'input seal changed during build')
    write_json(out/'kernel.json', records)
    receipt = {'status':'passed','started_utc':started,'finished_utc':datetime.now(timezone.utc).isoformat(),
               'seconds':round(monotonic()-clock, 3), 'fresh_overlay':True, 'compiler':version,
               'input_manifest_sha256':input_seal, 'mathlib':pins['mathlib'],
               'formal_conjectures':pins['formal_conjectures'], 'reducers_snapshot':pins['reducers_snapshot'],
               'builds':builds,'kernel':summary,'retained_sources':donor_bytes(root),
               'driver_tests':test_output.strip(), 'finite_controls':controls,
               'output_sha256':hashtree(out, {'compiler.log','kernel.json'}), 'registered_completions':0}
    write_json(out/'replay.json', receipt)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fc', type=Path, help='prepared pinned Formal Conjectures root')
    parser.add_argument('--out', type=Path, help='a new evidence directory outside the package and FC')
    parser.add_argument('--verify-only', action='store_true', help='verify the complete shipped inventory and evidence')
    parser.add_argument('--first-receipt', action='store_true', help='record a first run on the strictly input-only edition')
    args = parser.parse_args()
    if args.verify_only and (args.first_receipt or args.fc or args.out):
        parser.error('--verify-only takes no build arguments')
    if not args.verify_only and (not args.fc or not args.out):
        parser.error('a build requires --fc and --out')
    pins = verify(ROOT, args.first_receipt)
    if args.verify_only:
        print('Complete package inventory and reference evidence verified.')
        return
    fc = args.fc.resolve(strict=True)
    out = reserve_output(args.out, [ROOT, fc])
    receipt = run(ROOT, fc, out, pins)
    print(f'Passed: {len(receipt["builds"])} fresh compilations, {receipt["kernel"]["constants"]} audited constants.')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(f'replay failed: {exc}')
