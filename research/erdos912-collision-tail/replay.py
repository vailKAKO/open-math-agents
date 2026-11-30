#!/usr/bin/env python3
"""Rebuild the Erdős 912 collision bounds and compare both accepted donors to their extracts."""

import argparse
from collections import defaultdict
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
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


def source_integrity(spec):
    modules = spec['modules']
    by_name = {m['module']: m for m in modules}
    declared = {m['file'] for m in modules}
    discovered = {f.relative_to(PACKAGE).as_posix() for f in (PACKAGE / 'src').rglob('*.lean')}
    if len(by_name) != len(modules) or len(declared) != len(modules) or declared != discovered:
        raise ValueError('The complete Lean source inventory differs from provenance.json')
    prior = set()
    for m in modules:
        name = m['module']
        if m['file'] != 'src/' + name.replace('.', '/') + '.lean':
            raise ValueError(f'Unexpected source path for {name}')
        data = verified(PACKAGE / m['file'], m['sha256'])
        imports = re.findall(r'^(?:public )?import ([^\s]+)[ \t]*$', data.decode().replace('\r\n', '\n'), re.M)
        names = [k.replace('«', '').replace('»', '') for k in imports]
        private = [k for k in names if k in by_name]
        if len(data) != m['bytes'] or private != m['private_imports'] or not set(private) <= prior:
            raise ValueError(f'Wrong size, private imports, or build order for {name}')
        prior.add(name)
    for key in ('sieve_extraction', 'pnt_extraction'):
        region = spec[key]
        original = (PACKAGE / by_name[region['complete_module']]['file']).read_bytes()
        extract = (PACKAGE / by_name[region['extracted_module']]['file']).read_bytes()
        a, b, size = region['original_offset'], region['extraction_offset'], region['bytes']
        if len(extract[b:]) != size or sha(extract[b:]) != region['sha256'] or original[a:a+size] != extract[b:]:
            raise ValueError(f'The attributed byte region differs in {key}')
    for graph in spec['donor_graphs'].values():
        ref = gzip.decompress(verified(PACKAGE / graph['file'], graph['sha256']))
        if sha(ref) != graph['canonical_sha256']:
            raise ValueError(f'The canonical graph differs for {graph["root"]}')
    control = spec['finite_control']
    verified(PACKAGE / control['file'], control['sha256'])
    verified(PACKAGE / control['expected_file'], control['expected_sha256'])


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


def check_warnings(output, module):
    lines = [line for line in output.splitlines() if 'warning: ' in line]
    records = []
    for line in lines:
        match = re.search(r':(\d+):(\d+): warning: (.*)$', line)
        if not match:
            raise ValueError(f'Unrecognized warning: {line}')
        row, col, message = match.groups()
        records.append(f'{row}:{col}: {message.rstrip()}')
    if len(records) != module['warnings_count'] or sha('\n'.join(records).encode()) != module['warning_fingerprint']:
        raise ValueError(f'Inherited warning diagnostics changed in {module["module"]}')
    return len(records)


def private_imports(output, build, names):
    found = {Path(row).resolve() for row in output.splitlines() if row.strip()}
    for name in names:
        obj = build / (name.replace('.', '/') + '.olean')
        if not obj.is_file() or obj.resolve() not in found:
            raise ValueError(f'--deps did not resolve the fresh {name}.olean')
    return names


def graph_rows(output, spec):
    marker = spec['marker'] + ' '
    rows = {}
    for line in output.splitlines():
        if line.startswith(marker):
            item = json.loads(line[len(marker):])
            name, uses = item['decl'], item['uses']
            if name in rows or len(uses) != len(set(uses)):
                raise ValueError(f'Duplicate graph declaration or reference: {name}')
            rows[name] = sorted(uses)
    pending, visited = [spec['root']], set()
    while pending:
        n = pending.pop()
        if n not in rows:
            raise ValueError(f'Missing graph root {n}')
        if n not in visited:
            visited.add(n)
            pending.extend(dep for dep in rows[n] if dep in rows)
    internal = sum(k in rows for deps in rows.values() for k in deps)
    count = sum(map(len, rows.values()))
    ref = json.loads(gzip.decompress((PACKAGE / spec['file']).read_bytes()))
    if visited != set(rows) or rows != ref or (len(rows), count, internal) != (spec['declarations'], spec['outgoing_references'], spec['internal_references']):
        raise ValueError(f'Elaborated dependency rows differ for {spec["root"]}')
    return rows


def project_walk(output, spec):
    roots = defaultdict(lambda: defaultdict(set))
    for line in output.splitlines():
        if line.startswith('TAIL_ROOT '):
            _, result, module, name = line.split()
            if name in roots[result][module]:
                raise ValueError(f'Duplicate final-proof dependency {name}')
            roots[result][module].add(name)
    counts = {key: {m: len(v) for m, v in table.items()} for key, table in roots.items()}
    if counts != spec['project_walk_counts']:
        raise ValueError('Final project dependency counts changed')
    for key, info in spec['donor_graphs'].items():
        expected = set(json.loads(gzip.decompress((PACKAGE / info['file']).read_bytes())))
        module = 'PrimePairSieveDonor' if key == 'sieve' else 'PrimeNumberTheoremDonor'
        for result, modules in roots.items():
            if key == 'pnt' and result.endswith('.uniform_tail_collision_bound'):
                if module in modules:
                    raise ValueError('The uniform collision proof unexpectedly requires the PNT')
                continue
            actual = {n.replace('_private.PrimePairSieveDonor.', '_private.PrimePairSieve.') for n in modules[module]}
            if expected != actual:
                raise ValueError(f'{result} reaches a different {key} proof')
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fc', required=True, type=Path, help='pinned Formal Conjectures checkout with built external dependencies')
    parser.add_argument('--out', required=True, type=Path, help='parent for a fresh, unique per-invocation directory')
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
        for directory, label in [(PACKAGE, '<package>'), (run, '<run>'), (fc, '<fc>')]:
            text = text.replace(str(directory), label)
        return text

    def begin(name):
        state['current_stage'] = name
        save(report, state)
        print(f'Checking {name}', flush=True)

    def record(name, proc, began, source_hash, action):
        text = portable(proc.stdout)
        data = text.encode()
        logfile = logs / (name + '.log')
        if len(data) > 16384:
            logfile = logfile.with_suffix('.log.gz')
            data = gzip.compress(data, mtime=0)
        logfile.write_bytes(data)
        row = dict(stage=name, action=action, exit=proc.returncode, seconds=round(time.monotonic()-began, 3),
                   source_sha256=source_hash, log=logfile.relative_to(run).as_posix(), log_sha256=sha(data))
        state['stages'].append(row)
        save(report, state)
        if proc.returncode:
            raise RuntimeError(f'{name} {action} exited {proc.returncode}. See {row["log"]}')
        return row, text

    try:
        state.update(platform=platform.platform(), driver_sha256=sha(Path(__file__).read_bytes()))
        data = (PACKAGE / 'provenance.json').read_bytes()
        state['provenance_sha256'] = sha(data)
        spec = json.loads(data)
        source_integrity(spec)
        begin('environment')
        lean, env, version = environment(fc, spec)
        state.update(lean=version, formal_conjectures_commit=spec['formal_conjectures_commit'], mathlib_commit=spec['mathlib_commit'])
        env['LEAN_PATH'] = str(build) + os.pathsep + env['LEAN_PATH']
        options = dict(cwd=fc, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        for m in spec['modules']:
            name = m['module']
            begin(name)
            src = PACKAGE / m['file']
            obj = build / (name.replace('.', '/') + '.olean')
            obj.parent.mkdir(parents=True, exist_ok=True)
            began = time.monotonic()
            deps = subprocess.run([lean, '--deps', str(src)], **options)
            if deps.returncode:
                record(name, deps, began, m['sha256'], '--deps')
            try:
                fresh = private_imports(deps.stdout, build, m['private_imports'])
            except ValueError:
                record(name, deps, began, m['sha256'], '--deps')
                raise
            args = [] if m['warnings_count'] else ['-DwarningAsError=true']
            cmd = [lean, '-j1', '--root=' + str(PACKAGE / 'src'), *args, '-o', str(obj), str(src)]
            row, output = record(name, subprocess.run(cmd, **options), began, m['sha256'], 'compile')
            if not obj.is_file():
                raise RuntimeError(f'Lean produced no {name}.olean')
            row.update(private_imports=fresh, warnings=check_warnings(output, m), axioms=parse_axioms(output, m['audits']))
            for graph in spec['donor_graphs'].values():
                if name in graph['modules']:
                    graph_rows(output, graph)
                    row['graph'] = {k: graph[k] for k in ('root','canonical_sha256','declarations','outgoing_references','internal_references')}
            if name == 'ReviewControls':
                row['project_walk'] = project_walk(output, spec)
            save(report, state)
        begin('finite_control')
        control = spec['finite_control']
        began = time.monotonic()
        cmd = [sys.executable, '-I', '-B', str(PACKAGE / control['file'])]
        row, output = record('finite_control', subprocess.run(cmd, **options), began, control['sha256'], 'enumerate')
        finite = json.loads(output)
        if finite != json.loads((PACKAGE / control['expected_file']).read_text()):
            raise ValueError('Exact finite-cutoff evidence differs from the reference')
        row['cases'] = finite['rational_cutoffs']
        state.update(status='passed', current_stage='complete')
    except (Exception, KeyboardInterrupt) as exc:
        state.update(status='failed', error={'type': type(exc).__name__, 'message': portable(str(exc))})
    state.update(finished_utc=now(), seconds=round(time.monotonic()-started, 3))
    save(report, state)
    print(f'{state["status"]} at {state["current_stage"]} in {state["seconds"]:.3f}s', flush=True)
    if state['status'] == 'failed':
        print(state['error']['message'], file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
