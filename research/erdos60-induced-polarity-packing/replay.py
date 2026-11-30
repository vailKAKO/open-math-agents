#!/usr/bin/env python3
"""Verify the source bundle or replay it privately against a pinned, built FC checkout."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

PKG = Path(__file__).resolve().parent
PROVENANCE_SHA256 = '54eabb7e9e77bb7923213802b37c7b3d062871535746822f8e459c0696684d64'
NATIVE = 'FormalConjectures.ErdosProblems.60'
REDUCER = 'OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1'
REDUCTION = 'OMA.R_Erdos60_erdos_60_variants_two_copies_R1'
PARENT = 'Erdos60.erdos_60.variants.two_copies'
CLOSE = 'Unit11.merged_close_path'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
LIB = Path('.lake/build/lib/lean')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def now():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(data):
    return sha(json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode())


def save(file, data):
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=file.parent, delete=False) as f:
        temp = Path(f.name)
        json.dump(data, f, ensure_ascii=False, sort_keys=True, indent=2)
        f.write('\n')
    temp.replace(file)


def modfile(name, ext='.lean'):
    return Path(*name.split('.')).with_suffix(ext)


def lean_name(name):
    return name.replace('.60', '.«60»')


def tree_files(root):
    files = set()
    for base, dirs, names in os.walk(root, followlinks=False):
        base = Path(base)
        if base == root and '.git' in dirs:
            dirs.remove('.git')
        for name in dirs + names:
            path = base / name
            require(not path.is_symlink(), 'Unexpected symlink: '+path.relative_to(root).as_posix())
        for name in names:
            if base == root and name == '.git':
                continue
            path = base / name
            require(path.is_file(), 'Expected an ordinary file')
            files.add(path.relative_to(root).as_posix())
    return files


def verify_package(root):
    provenance = (root/'provenance.json').read_bytes()
    require(sha(provenance) == PROVENANCE_SHA256, 'Changed source manifest')
    spec = json.loads(provenance)
    fixed = dict(spec['auxiliary_inputs'])
    modules = {}
    staged = {}
    for row in spec['modules']:
        name, filename = row['module'], row['file']
        require(name not in modules and filename == (Path('src')/modfile(name)).as_posix(), 'Bad module manifest')
        modules[name] = row
        fixed[filename] = row
    expected = set(fixed) | {'.gitattributes','NOTICE','README.md','REVIEW.md','replay.py','provenance.json'}
    require(tree_files(root) == expected | {'SHA256SUMS'}, 'Incomplete or unexpected package inventory')
    checks = {}
    for line in (root/'SHA256SUMS').read_text().splitlines():
        match = re.fullmatch(r'([a-f0-9]{64})  (.+)', line)
        require(match is not None and match[2] not in checks, 'Malformed inventory')
        checks[match[2]] = match[1]
    require(set(checks) == expected, 'Checksum inventory differs from manifest')
    for filename in sorted(expected):
        data = (root/filename).read_bytes()
        digest = sha(data)
        if filename in fixed:
            entry = fixed[filename]
            require(digest == entry['sha256'] and len(data) == entry['bytes'], 'Pinned bytes differ: '+filename)
            blob = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
            require(blob == entry['blob_sha1'], 'Wrong source blob: '+filename)
            staged[filename] = data
        require(digest == checks[filename], 'Inventory mismatch: '+filename)
    built = set()
    for name, row in modules.items():
        imports = ['Init'] + [n.replace('«60»', '60') for n in re.findall(
            r'^(?:public )?import (\S+)$', staged[row['file']].decode(), re.M)]
        require(imports == row['direct_imports'] and (set(imports) & modules.keys()) <= built,
                'Import list or order differs: '+name)
        built.add(name)
    main = staged['src/Erdos60Packing.lean']
    h2 = staged['src/AcceptedH2.lean']
    require(main.splitlines()[0] == h2.splitlines()[0], 'Different H2 import')
    copied = h2.split(b'\n', 1)[1].strip().replace(b'/-!', b'/-', 1)
    copied = copied.replace(b'theorem OMA.solution ', b'theorem Unit11.merged_close_path ', 1)
    polar = staged['src/PolarAux.lean'].split(b'\n', 1)[1].strip().replace(b'/-!', b'/-', 1)
    split = staged['src/PublishedSplit.lean']
    defs = split[split.index(b'abbrev Remaining '):split.index(b'private def middle ')]
    for label, section, target in [('H2', copied, main), ('PolarAux', polar, main),
                                  ('split_definitions', defs, staged['src/SplitControl.lean'])]:
        require(target.count(section) == 1 and spec['embedded_spans'][label] ==
                {'bytes':len(section), 'sha256':sha(section)}, 'Embedded source differs: '+label)
    return spec, staged, sha((root/'SHA256SUMS').read_bytes())


def revision(checkout):
    # A checkout may be a worktree or have packed refs. Reading these files needs no Git subprocess.
    marker = checkout/'.git'
    if marker.is_file():
        ref = marker.read_text().strip()
        require(ref.startswith('gitdir: '), 'Unrecognized checkout metadata')
        marker = checkout/ref[8:]
    head = (marker/'HEAD').read_text().strip()
    if not head.startswith('ref: '):
        return head
    name = head[5:]
    common = marker/(marker/'commondir').read_text().strip() if (marker/'commondir').is_file() else marker
    for base in (marker, common):
        if (base/name).is_file():
            return (base/name).read_text().strip()
        if (base/'packed-refs').is_file():
            for line in (base/'packed-refs').read_text().splitlines():
                if line.endswith(' '+name):
                    return line.split()[0]
    raise ValueError('Cannot resolve checkout revision')


class Run:
    def __init__(self, fc, output):
        self.fc = fc
        output.mkdir(parents=True, exist_ok=True)
        self.root = Path(tempfile.mkdtemp(prefix='run-', dir=output)).resolve()
        self.evidence = self.root/'evidence'
        self.logs = self.evidence/'logs'
        self.lib = self.root/'lib'
        self.src = self.root/'src'
        self.views = self.root/'fc-utilities'
        self.tmp = self.root/'tmp'
        for d in (self.evidence, self.logs, self.lib, self.src, self.views, self.tmp):
            d.mkdir()
        self.tokens = {PKG:'<PACKAGE>', self.root:'<RUN>', output:'<OUTPUT>', fc:'<FC>',
                       Path(sys.executable):'<PYTHON>', Path.home():'<HOME>'}
        self.env = {k:v for k,v in os.environ.items() if not k.startswith(
            ('LEAN','ELAN','LAKE','DYLD','LD_','PYTHON'))}
        self.env.update(TMPDIR=str(self.tmp), PYTHONDONTWRITEBYTECODE='1')
        self.state = {'format':1, 'status':'running', 'started_utc':now(), 'stage':'source-identity',
                      'processes':[], 'stages':[], 'modules':{}, 'controls':{}, 'registered_closures':0,
                      'conditional_premise':'Unit11.Residual', 'path_tokens':{
                         '<PACKAGE>':'portable source bundle','<RUN>':'this unique run directory',
                         '<FC>':'supplied checkout','<TOOLCHAIN>':'verified compiler prefix',
                         '<LEAN-LAUNCHER>':'installed compiler launcher','<PYTHON>':'Python interpreter',
                         '<OUTPUT>':'user-supplied output parent','<HOME>':'user home directory'}}
        self.objects = {}
        self.census = {}
        self.graphs = {}
        self.stage('source-identity')

    def portable(self, text):
        text = str(text)
        for source, token in sorted(self.tokens.items(), key=lambda item:-len(str(item[0]))):
            text = text.replace(str(source),token)
        return text

    def flush(self):
        save(self.evidence/'receipt.json', self.state)

    def stage(self, name):
        if self.state['stages']:
            self.state['stages'][-1]['status'] = 'passed'
        self.state['stage'] = name
        self.state['stages'].append({'name':name,'status':'running'})
        self.flush()

    def call(self, label, args, *, env=None, cwd=None, expected=0, prefix_probe=False):
        argv = list(map(str,args))
        started = time.monotonic()
        result = subprocess.run(argv, cwd=cwd or self.root, env=self.env if env is None else env,
                                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        raw = result.stdout.decode('utf-8',errors='replace')
        if prefix_probe and result.returncode == 0:
            self.tokens[Path(raw.strip()).resolve()] = '<TOOLCHAIN>'
        log = self.logs/(label+'.txt')
        log.write_text(self.portable(raw))
        self.state['processes'].append({'label':label,'argv':[self.portable(a) for a in argv],
            'cwd':self.portable(cwd or self.root),'seconds':round(time.monotonic()-started,3),
            'exit_code':result.returncode,'expected_exit':expected,'log':'logs/'+log.name,
            'log_sha256':sha(log.read_bytes())})
        self.flush()
        require(result.returncode == expected, label+' exited '+str(result.returncode)+'; see logs/'+log.name)
        return raw

    def environment(self, pins):
        require(revision(self.fc) == pins['fc_commit'], 'Wrong Formal Conjectures revision')
        for rel,digest in pins['host_file_sha256'].items():
            require(sha((self.fc/rel).read_bytes()) == digest,'Wrong FC input: '+rel)
        packages = self.fc/'.lake/packages'
        lake = json.loads((self.fc/'lake-manifest.json').read_bytes())
        revisions = {p['name']:p['rev'] for p in lake['packages']}
        require(revisions == pins['lake_packages'], 'Wrong Lake package pins')
        for name,rev in revisions.items():
            require(revision(packages/name) == rev, 'Wrong dependency revision: '+name)
        elan_home = Path(os.environ.get('ELAN_HOME', Path.home()/'.elan')).expanduser()
        official = elan_home/'toolchains'/pins['toolchain'].replace('/','--').replace(':','---')/'bin/lean'
        launcher = str(official) if official.is_file() else shutil.which('lean')
        require(launcher, 'Install the pinned Lean toolchain and make lean available on PATH')
        self.tokens[Path(launcher)] = '<LEAN-LAUNCHER>'
        prefix = Path(self.call('compiler-prefix',[launcher,'--print-prefix'],cwd=self.fc,prefix_probe=True).strip()).resolve(strict=True)
        self.lean = prefix/'bin/lean'
        self.core = prefix/'lib/lean'
        self.env['PATH'] = str(prefix/'bin') + os.pathsep + self.env.get('PATH','')
        version = self.call('compiler-version',[self.lean,'--version']).strip()
        require('version '+pins['toolchain'].split(':v')[-1]+',' in version and
                'commit '+pins['lean_commit']+',' in version,'Wrong Lean version or commit')
        cache = self.fc/LIB
        for stem in ('FormalConjecturesUtil','FormalConjecturesForMathlib'):
            require((cache/stem).is_dir() and (cache/(stem+'.olean')).is_file(), 'Missing FC utility '+stem)
            (self.views/stem).symlink_to(cache/stem,target_is_directory=True)
            for f in cache.glob(stem+'.*'):
                if f.suffix in {'.olean','.ir','.private','.server','.sig'}:
                    (self.views/f.name).symlink_to(f)
        self.external = {'Init':self.core,'Lean':self.core,'Mathlib':packages/'mathlib'/LIB,
                         'FormalConjecturesUtil':self.views}
        dep_roots = [packages/p['name']/LIB for p in lake['packages']]
        self.search = [self.lib,self.views]+[p for p in dep_roots if p.is_dir()]
        self.env['LEAN_PATH'] = os.pathsep.join(map(str,self.search))
        for name in self.manifest:
            require(not any((p/modfile(name,'.olean')).exists() for p in self.search+[self.core]),
                    'A packaged module is already visible before staging: '+name)
        self.state['environment'] = {'compiler':version,'fc_revision':pins['fc_commit'],'lake_packages':revisions,
            'compiler_binary_sha256':sha(self.lean.read_bytes()),
            'search_path':[self.portable(p) for p in self.search]+['<TOOLCHAIN>/lib/lean'],
            'cache_entry_sha256':{n:sha((p/modfile(n,'.olean')).read_bytes()) for n,p in [
                ('Mathlib',self.external['Mathlib']),('FormalConjecturesUtil',self.views),
                ('FormalConjecturesForMathlib',self.views)]}}
        self.flush()

    def dependencies(self, label, source, imports):
        output = self.call(label+'-deps',[self.lean,'--deps',source])
        actual = set()
        for line in output.splitlines():
            path = Path(line)
            require(path.is_absolute() and path.suffix == '.olean' and path.is_file(),label+': malformed dependency')
            actual.add(path.resolve(strict=True))
        expected = {}
        for name in imports:
            if name in self.manifest:
                require(name in self.objects,label+': private module was never built: '+name)
                self.check_object(name)
                file = self.lib/modfile(name,'.olean')
            else:
                file = self.external[name.split('.')[0]]/modfile(name,'.olean')
            expected[name] = file.resolve(strict=True)
        require(actual == set(expected.values()),label+': direct import resolved outside the expected roots')
        return {n:self.portable(f) for n,f in expected.items()}

    def object_parts(self, name):
        main = self.lib/modfile(name,'.olean')
        stem = main.with_suffix('')
        parts = {}
        for ext in ('.olean','.olean.private','.olean.server','.ir','.ir.sig'):
            file = stem.parent/(stem.name+ext)
            if file.exists():
                require(file.resolve(strict=True) == file,'Unexpected symlink in private objects')
                parts[ext] = sha(file.read_bytes())
        return parts

    def check_object(self, name):
        require(self.object_parts(name) == self.objects[name], 'Built object changed: '+name)

    def compile(self, row, data):
        name = row['module']
        file = self.src/modfile(name)
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(data)
        require(sha(file.read_bytes()) == row['sha256'],'Staged source differs: '+name)
        obj = self.lib/modfile(name,'.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        require(not self.object_parts(name),'Preexisting destination: '+name)
        deps = self.dependencies(name,file,row['direct_imports'])
        log = self.call(name,[self.lean,'--root='+str(self.src),'-o',obj,file])
        require(sha(file.read_bytes()) == row['sha256'] and obj.is_file(),'Source or object missing: '+name)
        warnings = re.findall(r':(\d+):(\d+): warning: (.*)',log)
        if name == NATIVE:
            require(warnings == [(str(n),'8','declaration uses `sorry`') for n in (41,58,70)],
                    'Unexpected catalogue warning inventory')
        elif name == 'HMYDonor':
            known = ('This file has no module docstring','Try this:', 'Used `tac1',
                     'Variable name ', '`push_neg` has been deprecated','automatically included section variable')
            require(len(warnings)==39 and all(w[2].startswith(known) for w in warnings),
                    'Unexpected historical donor diagnostics')
        else:
            require(not warnings, 'Unexpected compiler warning: '+name)
        self.objects[name] = self.object_parts(name)
        self.state['modules'][name] = {'source_sha256':row['sha256'],'source_bytes':len(data),
            'object_hashes':self.objects[name],'direct_imports':deps,'warning_count':len(warnings)}
        self.flush()

    def probe(self,label,imports,commands):
        file = self.src/(label+'.lean')
        text = '\n'.join('import '+lean_name(n) for n in imports)
        file.write_text(text+'\n\n/-! Verification against fresh private imports. -/\n\n'+commands+'\n')
        deps = self.dependencies(label,file,['Init',*imports])
        self.state.setdefault('fresh_imports',{})[label]=deps
        return self.call(label,[self.lean,'--root='+str(self.src),file])

def lean_array(names):
    return '#['+', '.join('`'+lean_name(n) for n in names)+']'


def checked_rows(report, diagnostic=False):
    rows = report['declarations']
    require(rows and len({r['name'] for r in rows}) == len(rows) >= report['serialized_count'],
            'Incomplete or duplicate census in '+report['module'])
    placeholders = {}
    for r in rows:
        name = r['name']
        axs = set(r['axioms'])
        require(not r['unsafe'] and r['kind'] != 'axiom', 'Unsafe declaration or new axiom: '+name)
        if diagnostic and 'sorryAx' in axs:
            placeholders[name] = sorted(axs)
            axs.remove('sorryAx')
        require(axs <= ALLOWED, 'Axioms outside allowlist: '+name)
    return placeholders


def source_control(run):
    altered = run.root/'controls'/'altered source'
    shutil.copytree(PKG,altered,ignore=shutil.ignore_patterns('.git'))
    relative = 'src/Erdos60Packing.lean'
    file = altered/relative
    data = file.read_bytes()
    old, new = '∀ k < Nat.card K,'.encode(), '∀ k ≤ Nat.card K,'.encode()
    require(data.count(old) == 1, 'Missing sharpness binder in control')
    file.write_bytes(data.replace(old,new))
    index = altered/'SHA256SUMS'
    text = index.read_text()
    line = sha(data)+'  '+relative
    require(text.count(line)==1,'Source control inventory')
    changed = sha(file.read_bytes())
    index.write_text(text.replace(line,changed+'  '+relative))
    raw = run.call('changed-source',[sys.executable,'-I','-B',altered/'replay.py','--check-package'],expected=1)
    verdict = json.loads(raw)
    require(verdict == {'status':'failed','error':'Pinned bytes differ: '+relative}, 'Unrelated source rejection')
    run.state['controls']['changed_source'] = {'file':relative,'change':'k < q to k ≤ q',
        'original_sha256':sha(data),'altered_sha256':changed,'ordinary_checksum_recomputed':True,
        'pinned_source_check':'rejected','child_exit_code':1}


def stale_control(run):
    case = run.root/'controls'/'stale module'
    fake_src, fake_lib = case/'src', case/'lib'
    source, obj = fake_src/modfile(NATIVE), fake_lib/modfile(NATIVE,'.olean')
    source.parent.mkdir(parents=True)
    obj.parent.mkdir(parents=True)
    source.write_text('def PackingStaleMarker : Nat := 17\nprivate theorem staleUnused : False := by sorry\n')
    output = run.call('stale-build',[run.lean,'--root='+str(fake_src),'-o',obj,source])
    require('declaration uses `sorry`' in output and obj.is_file(),'Invalid stale object fixture')
    probe = fake_src/'ReadMarker.lean'
    probe.write_text('import '+lean_name(NATIVE)+'\nimport CensusTools\n\n'
                     'example : PackingStaleMarker = 17 := rfl\n'
                     'run_cmd PackingCensus.dump '+lean_array([NATIVE])+'\n')
    poisoned = dict(run.env, LEAN_PATH=os.pathsep.join([str(fake_lib),run.env['LEAN_PATH']]))
    raw = run.call('stale-visible-control',[run.lean,'--root='+str(fake_src),probe],env=poisoned)
    records = [json.loads(line[7:]) for line in raw.splitlines() if line.startswith('CENSUS ')]
    require(len(records)==1,'Missing stale declaration census')
    orphan = [r for r in records[0]['declarations'] if r['private'] and 'sorryAx' in r['axioms']]
    require(len(orphan)==1 and 'staleUnused' in orphan[0]['name'],'Hidden unused proof was missed')
    try:
        checked_rows(records[0])
    except ValueError as error:
        require(str(error)=='Axioms outside allowlist: '+orphan[0]['name'],'Unrelated canary rejection')
    else:
        raise ValueError('Census accepted an unreferenced private placeholder')
    absent = run.call('missing-native-control',[run.lean,'--root='+str(fake_src),probe],expected=1)
    require("unknown module prefix 'FormalConjectures'" in absent or
            ('object file' in absent and lean_name(NATIVE) in absent), 'Unrelated missing-native error')
    run.state['controls']['stale_object'] = {'module':NATIVE,'object_sha256':sha(obj.read_bytes()),
        'visible_control_exit':0,'private_missing_import_exit':1,'unused_private_rejected':orphan[0],
        'canary_in_production_search_path':False}
    run.flush()


def reachable(graph, roots, module=None):
    seen = set()
    todo = list(roots)
    while todo:
        n = todo.pop()
        if n in seen or n not in graph or (module is not None and graph[n]['owner'] != module):
            continue
        seen.add(n)
        todo.extend(name for name,_ in graph[n]['deps'])
    return seen


def canonical_edges(graph, roots, module):
    nodes = reachable(graph,roots,module)
    def rename(n):
        n = n.replace('_private.'+module+'.','_private.LOCAL.')
        n = n.replace('Erdos60PolaritySplit.','SPLIT.').replace('Unit11.SplitControl.','SPLIT.')
        for h2 in ('OMA.solution',CLOSE):
            if n==h2 or n.startswith(h2+'.'):
                return 'H2_EXPORT'+n[len(h2):]
        return n
    mapped = {}
    for n in nodes:
        r = graph[n]
        mapped[rename(n)] = [r['kind'],r['has_value'],r['unsafe'],
            sorted([rename(d),'LOCAL' if m==module else m] for d,m in r['deps'])]
    require(len(mapped)==len(nodes),'Name normalization collision in '+module)
    fringe = {d for n in nodes for d,_ in graph[n]['deps'] if d not in nodes}
    return mapped,len(fringe)


def audit_math(run, baseline):
    for label,job in baseline['audit_groups'].items():
        imports = job['imports']+['CensusTools','BoundaryTools']
        commands = ('run_cmd PackingCensus.dump '+lean_array(job['census_modules'])+'\n'
                    'run_cmd PackingReviewAudit.dump '+lean_array(job['boundary_modules'])+' '+lean_array(job['roots']))
        if label == 'Split':
            commands += ('\nrun_cmd PackingReviewAudit.dump '+lean_array(['SplitConsumer'])+' '+
                         lean_array(['PackingReview.publishedPlusTwo','PackingReview.publishedPlusThree']))
        log = run.probe('Census'+label,imports,commands)
        modules = set()
        graphs = []
        for line in log.splitlines():
            if line.startswith('CENSUS '):
                report = json.loads(line[7:])
                name = report['module']
                require(name not in run.census and name in job['census_modules'],'Unexpected repeated census: '+name)
                checked_rows(report)
                by_name = {r['name']:sorted(r['axioms']) for r in report['declarations']}
                for n,axs in baseline['named_axioms'][name].items():
                    require(by_name.get(n)==sorted(axs),'Named axiom mismatch: '+n)
                run.census[name] = report
                modules.add(name)
            elif line.startswith('['):
                graphs.append(json.loads(line))
            else:
                raise ValueError('Unexpected output in Census'+label)
        require(modules==set(job['census_modules']) and len(graphs)==(2 if label=='Split' else 1),
                'Incomplete reports in '+label)
        rows = graphs[0]
        graph = {r['name']:r for r in rows}
        require(len(graph)==len(rows) and set(job['roots']) <= graph.keys(),'Missing boundary roots: '+label)
        for r in rows:
            r['deps'] = sorted(r['deps'])
            require(not r['unsafe'] and r['kind']!='axiom','Unsafe elaborated proof boundary: '+r['name'])
            for d,owner in r['deps']:
                require(owner not in job['boundary_modules'] or d in graph,'Missing local edge: '+d)
                require(not d.startswith('Erdos60.erdos_60') and d!='sorryAx','Catalogue proof in boundary: '+d)
        require(canonical(sorted(rows,key=lambda r:r['name']))==job['kernel_edge_graph_sha256'],
                'Elaborated proof boundary differs from sealed review: '+label)
        run.graphs[label] = graph
        if label=='Split':
            bridge = {r['name']:r for r in graphs[1]}
            plus = 'PackingReview.publishedPlusTwo'
            lower = 'Unit11.SplitControl.old_pair_paths_plus_two'
            use = {n for n,_ in bridge[plus]['deps']}
            require({lower,'Erdos60PolaritySplit.threePaths','Erdos60PolaritySplit.split'} <= use and
                    'Erdos60PolaritySplit.old_pair_paths' not in use,'Published split bridge mismatch')
            require(plus in reachable(bridge,['PackingReview.publishedPlusThree']),'Published old type bridge mismatch')
            run.state['published_split_consumer']={'export':plus,'uses':sorted({lower,'Erdos60PolaritySplit.threePaths','Erdos60PolaritySplit.split'})}
        save(run.evidence/'axiom-census.json',run.census)
    clean = {name for name,row in run.manifest.items() if row['role']=='mathematics'}
    require(set(run.census)==clean and set(baseline['named_axioms'])==clean,'Incomplete mathematical module coverage')
    counts = {n:len(r['declarations']) for n,r in run.census.items()}
    run.state['clean_census'] = {'allowlist':sorted(ALLOWED),'modules':counts,'total':sum(counts.values()),
        'private_names':sum(r['private'] for rep in run.census.values() for r in rep['declarations']),
        'file':'axiom-census.json','sha256':sha((run.evidence/'axiom-census.json').read_bytes())}


def check_boundaries(run, baseline):
    integrated = run.graphs['Integrated']
    origins = {'merged_H2':'H2','auxiliary_polarity':'Aux','published_split_definitions':'Split'}
    comparisons = {}
    for key,ref in baseline['dependency_comparisons'].items():
        old,k = canonical_edges(run.graphs[origins[key]],ref['original_roots'],ref['original_module'])
        new,j = canonical_edges(integrated,ref['integrated_roots'],ref['integrated_module'])
        digest = sha(json.dumps(new,sort_keys=True,separators=(',',':')).encode())
        require(old==new and digest==ref['canonical_adjacency_sha256'] and
                len(new)==ref['compared_local_declarations'] and k==j==ref['external_constants'],
                'Copied declaration graph differs: '+key)
        comparisons[key] = {'canonical_adjacency_sha256':digest,'local':len(new),'external':j}
    routes = {}
    for root, entry in baseline['required_routes'].items():
        nodes = reachable(integrated,[root])
        require(set(entry['contains'])<=nodes and len(nodes)==entry['local_count'],'Changed consumer route: '+root)
        if root in {'PackingReview.inducedSharp','Unit11.Polarity.copies_after_adding','Unit11.SplitControl.old_pair_paths_plus_two'}:
            require('Unit11.Residual' not in nodes and REDUCTION+'.H1' not in nodes,'Conditional family bound')
        routes[root] = entry
    body = {'copies':comparisons,'routes':routes,'family_scope':'restricted induced subgraphs',
            'conditional_premise':'Unit11.Residual','registered_closures':0}
    save(run.evidence/'boundaries.json',body)


def original_diagnostic(run):
    log = run.probe('CatalogueDiagnostic',[NATIVE,'CensusTools'],
        'run_cmd PackingCensus.dump '+lean_array([NATIVE])+'\n#print axioms '+PARENT)
    rows = [json.loads(line[7:]) for line in log.splitlines() if line.startswith('CENSUS ')]
    require(len(rows)==1 and rows[0]['module'].replace('«60»','60')==NATIVE,'Bad catalogue diagnostic')
    with_sorry = checked_rows(rows[0],diagnostic=True)
    expected = {'Erdos60.erdos_60','Erdos60.erdos_60.variants.he_ma_yang',PARENT}
    require(set(with_sorry)==expected and any(line.startswith("'"+PARENT+"' depends on axioms:")
            and 'sorryAx' in line for line in log.splitlines()),'Stock placeholder diagnostic differs')
    save(run.evidence/'catalogue-diagnostic.json',rows[0])
    run.state['catalogue_diagnostic']={'contains_sorryAx':sorted(with_sorry),'included_in_clean_census':False}


def replay(run):
    spec, staged, inventory = verify_package(PKG)
    run.manifest = {r['module']:r for r in spec['modules']}
    baseline = json.loads(staged['verification/review-baseline.json'])
    run.state.update(provenance_sha256=PROVENANCE_SHA256,inventory_sha256=inventory,
                     package_files=len(tree_files(PKG)),lean_modules=len(run.manifest))
    run.stage('changed-source-control')
    source_control(run)
    run.stage('pinned-environment')
    run.environment(spec['environment'])
    run.stage('census-tool')
    tool = run.manifest['CensusTools']
    run.compile(tool,staged[tool['file']])
    run.stage('stale-object-and-missing-import-controls')
    stale_control(run)
    run.stage('fresh-source-build')
    for name,row in run.manifest.items():
        if name!='CensusTools':
            run.compile(row,staged[row['file']])
    run.stage('complete-mathematical-census')
    audit_math(run,baseline)
    run.stage('elaborated-boundaries')
    check_boundaries(run,baseline)
    run.stage('original-placeholder-diagnostic')
    original_diagnostic(run)
    run.stage('finite-controls')
    finite = {}
    for relative, expected in baseline['finite_result_sha256'].items():
        program = run.root/relative
        program.parent.mkdir(exist_ok=True)
        program.write_bytes(staged[relative])
        require(sha(program.read_bytes())==spec['auxiliary_inputs'][relative]['sha256'],'Changed finite program')
        data = json.loads(run.call('finite-'+program.stem,[sys.executable,'-I','-B',program]))
        require(canonical(data)==expected,'Finite output differs: '+relative)
        finite[relative] = data
    save(run.evidence/'finite-controls.json',finite)
    run.stage('kernel-recheck')
    modules = ['Erdos60Packing','SplitControl','NativeConsumer','SplitConsumer']
    for name in run.manifest:
        run.check_object(name)
    checker = run.lean.parent/'leanchecker'
    require(checker.is_file(),'Missing leanchecker in the pinned compiler distribution')
    raw = run.call('kernel-recheck',[checker,'-v',*modules])
    require(sorted(re.findall(r'^replaying (\S+)$',raw,re.M))==sorted(modules),'Partial kernel recheck')
    run.state['kernel_rechecked_modules']=modules
    require(verify_package(PKG)[2]==inventory,'Package changed during replay')
    run.state['stages'][-1]['status']='passed'
    run.state.update(stage='complete',status='passed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fc',type=Path,help='pinned, built Formal Conjectures checkout')
    parser.add_argument('--output',type=Path,help='parent directory for new isolated runs')
    parser.add_argument('--check-package',action='store_true',help='verify immutable input bytes only')
    args = parser.parse_args()
    if args.check_package:
        if args.fc or args.output:
            parser.error('--check-package is a standalone check')
        try:
            _,_,digest = verify_package(PKG)
            print(json.dumps({'status':'passed','inventory_sha256':digest}))
            return 0
        except (OSError,ValueError,KeyError) as exc:
            print(json.dumps({'status':'failed','error':str(exc).replace(str(PKG),'<PACKAGE>')}))
            return 1
    if not (args.fc and args.output):
        parser.error('replay requires --fc and --output')
    fc = args.fc.expanduser().resolve()
    output = args.output.expanduser().resolve()
    if output.is_relative_to(PKG) or output.is_relative_to(fc):
        parser.error('--output must be outside the package and the FC checkout')
    run = Run(fc,output)
    start = time.monotonic()
    try:
        replay(run)
    except (Exception,KeyboardInterrupt) as exc:
        run.state['stages'][-1]['status']='failed'
        run.state.update(status='failed',error=run.portable(str(exc)) or 'interrupted')
    run.state.update(finished_utc=now(),seconds=round(time.monotonic()-start,3))
    run.flush()
    print(run.state['status']+' '+run.root.name+'/evidence/receipt.json',flush=True)
    if run.state['status']!='passed':
        print(run.state['error'],file=sys.stderr)
    return int(run.state['status']!='passed')


if __name__=='__main__':
    raise SystemExit(main())
