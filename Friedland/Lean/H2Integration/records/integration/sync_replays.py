"""Refresh the dependency reports from complete, content-addressed leanchecker logs.
Never infer replay from a successful elaboration. A new log is accepted only
for its exact list of modules and the complete transitive input fingerprints.
"""
import argparse,json,hashlib,re,subprocess,sys
from pathlib import Path
from coverage import sha,here

def stamp(f):
    s=f.stat()
    return (s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)

def record_targets(record,db,imports,digest):
    if hashlib.sha256(json.dumps(record,sort_keys=True).encode()).hexdigest()!=digest:
        raise ValueError('Incorrect replay digest')
    cmd=record['invocation']
    if cmd[:2]!=['leanchecker','--verbose'] or record['returncode']!=0:raise ValueError('Replay failed')
    if db['toolchain'].split(':')[-1].lstrip('v') not in record['version']:raise ValueError('Lean version')
    names=cmd[2:]
    if not names or len(set(names))!=len(names):raise ValueError('Missing or duplicate module')
    lines=record['output'].splitlines()
    if sorted(lines)!=sorted('replaying '+n for n in names):raise ValueError('Wrong kernel targets')
    expected={}
    def visit(n):
        if n in expected:return
        entry=db['modules'][n]
        if entry['lean'] is not True:raise ValueError('Missing strict build '+n)
        expected[n]=[entry['source_sha256'],entry['olean_sha256']]
        for m in imports(n):visit(m)
    for n in names:visit(n)
    if record['inputs']!=expected:raise ValueError('Incomplete or stale dependency list')
    return names

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('--update',action='store_true',help='Publish validated local records and matching dependency reports')
    a=p.parse_args()
    root=a.work.resolve()
    dbfile=here/'checked.json'
    initial=dbfile.read_bytes()
    db=json.loads(initial)
    seen={}
    stats={}
    audited=set()
    def remember(f):
        marker=stamp(f)
        if stats.setdefault(f,marker)!=marker:raise ValueError('File changed '+str(f))
    def imports(n):
        if n in seen:return seen[n]
        meta=db['modules'][n]
        f=root/(n+'.lean')
        for path,field in [(f,'source_sha256'),(f.with_suffix('.olean'),'olean_sha256')]:
            remember(path)
            if sha(path)!=meta[field]:raise ValueError('Wrong input '+str(path))
        raw=f.read_text()
        if not meta['lean']:raise ValueError(n)
        if re.search('^#print axioms ',raw,re.M):
            log=here/meta['axiom_log']
            remember(log)
            subprocess.run([sys.executable,'-B',str(here.parents[1]/'audit.py'),str(f),str(log)],
                check=True,stdout=subprocess.DEVNULL)
            audited.add(n)
        seen[n]=[m for m in re.findall(r'^import ([\w.]+)',raw,re.M)
                 if m.split('.')[0] not in {'Mathlib','Lean','Std','Init'}]
        return seen[n]
    reports=sorted(here.glob('*_dependencies.json'))
    plans={}
    for f in reports:
        item=json.loads(f.read_bytes())
        if not item.get('source_and_olean'):raise ValueError('Source-only input')
        plans[f]=item['target']
    writes={}
    logs={f.name:f for f in here.glob('replay_*.json')}
    if a.update:logs.update({f.name:f for f in root.glob('replay_*.json')})
    checked=[]
    for name,f in sorted(logs.items()):
        remember(f)
        raw=f.read_bytes()
        row=json.loads(raw)
        targets=record_targets(row,db,imports,f.stem.removeprefix('replay_'))
        for n in targets:
            if not db['modules'][n]['leanchecker'] and not a.update:raise ValueError('Replay not recorded '+n)
            db['modules'][n]['leanchecker']=True
        checked+=targets
        writes[here/name]=raw
    print('Replayed modules with individual batch records',checked,flush=True)
    records=(here/'closure-partial.txt').read_text()
    secondary={n:(a,b) for n,a,b in re.findall(r'^(\w+) \d+ ([0-9a-f]{64}) ([0-9a-f]{64})$',records,re.M)}
    writes[dbfile]=(json.dumps(db,indent=2)+'\n').encode()
    manifest=hashlib.sha256(writes[dbfile]).hexdigest()
    for file,rootname in plans.items():
        result=dict(target=rootname,source_and_olean=True,toolchain=db['toolchain'],mathlib=db['mathlib'],
            manifest_sha256=manifest,leanchecker=[],environment_replay_only=[],build_only=[],axiom_reports=[])
        names=set()
        def walk(n):
            if n in names:return
            names.add(n)
            deps=imports(n)
            info=db['modules'][n]
            if n in audited:result['axiom_reports'].append(n)
            mode=('leanchecker' if info['leanchecker'] else 'environment_replay_only'
                  if secondary.get(n)==(info['source_sha256'],info['olean_sha256']) else 'build_only')
            result[mode].append(n)
            for m in deps:walk(m)
        walk(rootname)
        result['total']=len(names)
        writes[file]=(json.dumps(result,indent=2)+'\n').encode()
        print(rootname,len(result['leanchecker']),len(names),flush=True)
    if any(stamp(f)!=v for f,v in stats.items()) or dbfile.read_bytes()!=initial:
        raise ValueError('Changed inputs during audit')
    for file,raw in writes.items():
        if file.exists() and file.read_bytes()==raw:continue
        if not a.update:raise ValueError('Stale dependency report '+file.name)
        tmp=file.with_suffix('.tmp')
        tmp.write_bytes(raw)
        tmp.replace(file)
    print('Unique module inputs',len(seen),'audits',len(audited),'reports',len(reports))

if __name__=='__main__':main()
