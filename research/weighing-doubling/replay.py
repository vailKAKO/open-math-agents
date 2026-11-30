#!/usr/bin/env python3
"""Verify the complete distribution and replay the two known weighing-matrix families."""

import argparse
from collections import defaultdict
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import subprocess
import sys
import time
from uuid import uuid4

PACKAGE = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def now():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def save(path, state):
    temporary = path.with_suffix('.next')
    temporary.write_text(json.dumps(state, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    temporary.replace(path)


def verified(path, expected):
    data = path.read_bytes()
    if sha(data) != expected:
        raise ValueError(f'SHA-256 mismatch for {path}: expected {expected}, got {sha(data)}')
    return data


def checkout_head(path):
    gitdir = path / '.git'
    if gitdir.is_file():
        prefix, link = gitdir.read_text().strip().split(': ', 1)
        if prefix != 'gitdir':
            raise ValueError(f'Unrecognized checkout metadata at {path}')
        gitdir = (path / link).resolve()
    head = (gitdir / 'HEAD').read_text().strip()
    if not head.startswith('ref: '):
        return head
    ref = head.removeprefix('ref: ')
    common = (gitdir / (gitdir / 'commondir').read_text().strip()).resolve() if (gitdir / 'commondir').is_file() else gitdir
    for d in (gitdir, common):
        if (d / ref).is_file():
            return (d / ref).read_text().strip()
    if (common / 'packed-refs').is_file():
        for row in (common / 'packed-refs').read_text().splitlines():
            if row.endswith(' ' + ref):
                return row.split()[0]
    raise ValueError(f'Cannot resolve {ref} in {path}')


def environment(fc, spec):
    for file, expected in spec['host_file_sha256'].items():
        verified(fc / file, expected)
    for path, pin in [(fc, spec['formal_conjectures_commit']), (fc / '.lake/packages/mathlib', spec['mathlib_commit'])]:
        if checkout_head(path) != pin:
            raise ValueError(f'Checkout at {path} must be at {pin}')
    if not (fc / '.lake/build/lib/lean/FormalConjecturesUtil.olean').is_file():
        raise FileNotFoundError('Build the pinned Formal Conjectures and Mathlib dependencies first')
    env = os.environ.copy()
    env.pop('LEAN_PATH', None)
    env.pop('LEAN_SRC_PATH', None)
    lake = shutil.which('lake', path=env.get('PATH')) or shutil.which('lake', path=str(Path.home() / '.elan/bin'))
    if not lake:
        raise FileNotFoundError('Lake is unavailable')
    command = [lake, 'env', sys.executable, '-c', 'import json,os; print(json.dumps(dict(os.environ)))']
    env = json.loads(subprocess.check_output(command, cwd=fc, env=env, text=True))
    lean = shutil.which('lean', path=env['PATH'])
    if not lean:
        raise FileNotFoundError('The Lake environment did not provide Lean')
    version = subprocess.check_output([lean, '--version'], cwd=fc, env=env, text=True).strip()
    if spec['lean_commit'] not in version:
        raise ValueError(f'Unexpected Lean toolchain: {version}')
    return lean, env, version


def parse_axioms(output, names):
    reports = re.findall(r"^'([^'\n]+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    reports.extend((name, '') for name in re.findall(r"^'([^'\n]+)' does not depend on any axioms$", output, re.M))
    found = {name: [a.strip() for a in values.split(',')] if values.strip() else [] for name, values in reports}
    if len(found) != len(reports) or len(names) != len(set(names)) or set(found) != set(names):
        raise ValueError(f'Missing, unexpected or duplicate axiom report. Expected {names}, found {list(found)}')
    for name, axioms in found.items():
        if len(axioms) != len(set(axioms)) or not set(axioms) <= ALLOWED:
            raise ValueError(f'Unexpected axioms for {name}: {axioms}')
    return found


def private_imports(output, build, names):
    found = {Path(row).resolve() for row in output.splitlines() if row.strip()}
    for name in names:
        obj = build / (name.replace('.', '/') + '.olean')
        if not obj.is_file() or obj.resolve() not in found:
            raise ValueError(f'--deps did not resolve the fresh {name}.olean')
    return names


def manifest():
    rows = {}
    for i, line in enumerate((PACKAGE / 'SHA256SUMS').read_text(encoding='utf-8').splitlines(), start=1):
        match = re.fullmatch(r'([0-9a-f]{64})  (.+)', line)
        if not match:
            raise ValueError(f'Malformed SHA256SUMS entry on line {i}')
        expected, name = match.groups()
        path = PurePosixPath(name)
        file = PACKAGE / name
        if (not path.parts or path.is_absolute() or '..' in path.parts or str(path) != name or '\\' in name
                or file.resolve() != file or name == 'SHA256SUMS' or name in rows):
            raise ValueError(f'Invalid or duplicate manifest path on line {i}: {name}')
        verified(file, expected)
        rows[name] = expected
    if 'provenance.json' not in rows:
        raise ValueError('SHA256SUMS is missing provenance.json')
    return rows


def source_integrity(spec, files):
    required = set(spec['required_manifest_names'])
    if not required <= files.keys():
        raise ValueError(f'SHA256SUMS is missing required entries: {sorted(required - files.keys())}')
    modules = spec['modules']
    names = {item['module'] for item in modules}
    declared = {item['file'] for item in modules}
    actual = {p.relative_to(PACKAGE).as_posix() for p in (PACKAGE / 'src').rglob('*.lean')}
    if len(names) != len(modules) or len(declared) != len(modules) or declared != actual:
        raise ValueError('The packaged Lean modules differ from the source inventory')
    built = set()
    for item in modules:
        name = item['module']
        file = item['file']
        if file != 'src/' + name.replace('.', '/') + '.lean' or files.get(file) != item['sha256']:
            raise ValueError(f'Wrong manifest source identity for {name}')
        data = verified(PACKAGE / file, item['sha256'])
        imports = re.findall(r'^(?:public )?import ([^\s]+)[ \t]*$', data.decode().replace('\r\n','\n'), re.M)
        local = [m for m in imports if m in names]
        if len(data) != item['bytes'] or local != item['private_imports'] or not set(local) <= built:
            raise ValueError(f'Unexpected size, imports or build order for {name}')
        built.add(name)

    change = spec['changed_documentation']
    record = json.loads(verified(PACKAGE / change['record'], change['sha256']))
    frozen = verified(PACKAGE / spec['frozen_proof'], record['source_sha256'])
    corrected = verified(PACKAGE / spec['corrected_proof'], record['corrected_sha256'])
    verified(PACKAGE / spec['archived_review'], record['independent_review_sha256'])
    initial, old_end = change['frozen_range']
    same_initial, new_end = change['corrected_range']
    old_header = (PACKAGE / change['original_header']).read_bytes()
    new_header = (PACKAGE / change['corrected_header']).read_bytes()
    tail = frozen[old_end:]
    if (initial != same_initial or frozen[initial:old_end] != old_header or corrected[initial:new_end] != new_header
            or corrected != frozen[:initial] + new_header + tail or len(tail) != change['common_suffix_bytes']
            or sha(tail) != change['common_suffix_sha256'] or sha(tail) != record['unchanged_suffix_sha256']
            or len(corrected) != record['corrected_bytes'] or spec['archived_review_sha256'] != record['independent_review_sha256']):
        raise ValueError('The archived-to-public change must consist of the documented header replacement')
    finite = spec['finite_control']
    old = (PACKAGE / finite['historical_file']).read_bytes()
    new = verified(PACKAGE / finite['file'], finite['sha256'])
    verified(PACKAGE / finite['reference'], finite['reference_sha256'])
    region = finite['unchanged_computation']
    o, n, length = region['historical_offset'], region['public_offset'], region['bytes']
    if old[o:o+length] != new[n:n+length] or sha(new[n:n+length]) != region['sha256']:
        raise ValueError('The independent finite computation differs from the reviewed version')
    raw = ''.join(f'{files[p]}  {p}\n' for p in sorted(required)).encode()
    return sha(raw)


def proof_dependencies(output, reference):
    actual = defaultdict(lambda: defaultdict(list))
    for line in output.splitlines():
        if line.startswith('WEIGH_DEP '):
            _, root, module, name = line.split()
            actual[root][module].append(name)
    for modules in actual.values():
        for atoms in modules.values():
            atoms.sort()
    if actual != reference:
        raise ValueError('The checked project dependency lists differ from the frozen review')
    return {root: {module: len(atoms) for module, atoms in modules.items()} for root, modules in actual.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fc', required=True, type=Path, help='pinned, built Formal Conjectures support checkout')
    parser.add_argument('--out', required=True, type=Path, help='parent directory for unique replay receipts')
    args = parser.parse_args()
    fc = args.fc.expanduser().resolve()
    run = args.out.expanduser().resolve() / uuid4().hex
    run.mkdir(parents=True, exist_ok=False)
    logs, build, report = run / 'logs', run / 'lib', run / 'receipt.json'
    logs.mkdir()
    build.mkdir()
    started = time.monotonic()
    state = dict(run_id=run.name, status='running', started_utc=now(), current_stage='integrity', stages=[], threads=1)
    save(report, state)
    print(f'Receipt for this invocation: {report}', flush=True)

    def portable(text):
        for directory, label in [(PACKAGE,'<package>'),(run,'<run>'),(fc,'<fc>')]:
            text = text.replace(str(directory), label)
        return text

    def begin(stage):
        state['current_stage'] = stage
        save(report, state)
        print(f'Checking {stage}', flush=True)

    def run_step(name, action, proc, before, source_hash):
        output = portable(proc.stdout)
        file = logs / (name + '.log')
        file.write_text(output, encoding='utf-8')
        row = dict(stage=name, action=action, exit=proc.returncode, seconds=round(time.monotonic()-before, 3),
                   source_sha256=source_hash, log=file.relative_to(run).as_posix(), log_sha256=sha(file.read_bytes()))
        state['stages'].append(row)
        save(report, state)
        if proc.returncode:
            raise RuntimeError(f'{name} {action} exited {proc.returncode}; see {row["log"]}')
        return row, output

    try:
        state.update(platform=platform.platform(), driver_sha256=sha(Path(__file__).read_bytes()))
        inputs = manifest()
        spec = json.loads((PACKAGE / 'provenance.json').read_bytes())
        state.update(provenance_sha256=inputs['provenance.json'], replay_inputs_sha256=source_integrity(spec, inputs),
                     corrected_proof_sha256=inputs[spec['corrected_proof']], reviewed_source_sha256=inputs[spec['frozen_proof']],
                     unchanged_mathematical_suffix_sha256=spec['changed_documentation']['common_suffix_sha256'])
        begin('environment')
        lean, env, version = environment(fc,spec)
        state.update(lean=version, formal_conjectures_commit=spec['formal_conjectures_commit'], mathlib_commit=spec['mathlib_commit'])
        env['LEAN_PATH'] = str(build) + os.pathsep + env['LEAN_PATH']
        options = dict(cwd=fc, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        for item in spec['modules']:
            name = item['module']
            begin(name)
            file = PACKAGE / item['file']
            verified(file, item['sha256'])
            obj = build / (name.replace('.', '/') + '.olean')
            obj.parent.mkdir(parents=True, exist_ok=True)
            before = time.monotonic()
            deps = subprocess.run([lean, '--deps', str(file)], **options)
            if deps.returncode:
                run_step(name, '--deps', deps, before, item['sha256'])
            try:
                fresh = private_imports(deps.stdout, build, item['private_imports'])
            except ValueError:
                run_step(name, '--deps', deps, before, item['sha256'])
                raise
            flags = [] if item['warnings'] else ['-DwarningAsError=true']
            command = [lean, '-j1', '--root='+str(PACKAGE/'src'), *flags, '-o', str(obj), str(file)]
            row, output = run_step(name, 'compile', subprocess.run(command, **options), before, item['sha256'])
            warnings = [line.split(str(file.name)+':',1)[-1].replace(': warning: ',': ',1) for line in output.splitlines() if 'warning: ' in line]
            if not obj.is_file() or warnings != item['warnings']:
                raise ValueError(f'Expected artifact or diagnostics differ for {name}')
            row.update(private_imports=fresh, warnings=warnings, axioms=parse_axioms(output, item['audit_names']))
            if name == 'ReviewControls':
                ref = json.loads((PACKAGE/spec['expected_dependencies']).read_bytes())['independent_project_dependency_names']
                row['checked_project_dependencies'] = proof_dependencies(output,ref)
            save(report, state)
        begin('finite_control')
        finite = spec['finite_control']
        before = time.monotonic()
        command = [sys.executable,'-I','-B',str(PACKAGE/finite['file']),str(PACKAGE/spec['corrected_proof'])]
        row, output = run_step('finite_control','enumerate',subprocess.run(command,**options),before,finite['sha256'])
        data = json.loads(output)
        if data != json.loads((PACKAGE/finite['reference']).read_bytes()):
            raise ValueError('The finite reconstruction differs from the independent reference')
        row.update(skew_examples=data['skew_examples'], full_weight_examples=data['full_weight_examples'],
                   negative_controls=len(data['malformed']))
        if manifest() != inputs:
            raise ValueError('The distribution changed during this replay')
        state.update(status='passed', current_stage='complete')
    except (Exception, KeyboardInterrupt) as exc:
        state.update(status='failed', error={'type':type(exc).__name__, 'message':portable(str(exc))})
    state.update(finished_utc=now(), seconds=round(time.monotonic()-started,3))
    save(report,state)
    print(f'{state["status"]} at {state["current_stage"]} in {state["seconds"]:.3f}s',flush=True)
    if state['status'] == 'failed':
        print(state['error']['message'],file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
