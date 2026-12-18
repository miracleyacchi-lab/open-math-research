#!/usr/bin/env python3
"""Replay generated Lean drafts in dependency order on a guarded runner.
Call from an environment with pinned lean, leanchecker and LEAN_PATH.
Independent targets continue after a failure. Cache keys include all local
source dependencies, compiler version, and a required external pin label.
"""
import argparse, fcntl, hashlib, json, os, re, subprocess, time
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--source',action='append',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
p.add_argument('--external-pin',required=True,help='fingerprint of exact external Lean deps')
p.add_argument('--lock',type=Path,required=True)
p.add_argument('--lean-memory-mb',type=int,default=3350)
p.add_argument('--min-available-kib',type=int,default=4450000)
p.add_argument('--stage-seconds',type=int,default=135)
p.add_argument('target',nargs='+')
x=p.parse_args()
x.out=x.out.resolve()
x.out.mkdir(parents=True,exist_ok=True)
version=subprocess.check_output(['lean','--version'])
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(x.out),os.environ.get('LEAN_PATH','')]))
src={}
for root in x.source:
    for f in sorted(root.rglob('*.lean')):
        key=f.stem
        if key in src and src[key].read_bytes()!=f.read_bytes():
            raise SystemExit(f'Different sources for {key}: use one unambiguous layout')
        src[key]=f.resolve()

status={}
hashes={}
active=set()
def deps(f):
    for l in f.read_text().splitlines():
        if l.startswith('import '):
            yield from l.split()[1:]
def mem():
    with open('/proc/meminfo') as f:
        return int(next(l.split()[1] for l in f if l.startswith('MemAvailable:')))
def save():
    (x.out/'SUMMARY.json').write_text(json.dumps(status,indent=2)+'\n')
def build(m):
    if m in status: return status[m]=='passed'
    if m not in src: raise KeyError(m)
    if m in active: raise ValueError(f'cycle at {m}')
    active.add(m)
    f=src[m]; internals=[v for v in deps(f) if v in src]
    external=[v for v in deps(f) if v not in src]
    ok=[build(v) for v in internals]
    active.remove(m)
    if not all(ok):
        status[m]='blocked-by-import'; save()
        return False
    digest=hashlib.sha256(b'\0'.join([f.read_bytes(),version,x.external_pin.encode(),
        *(hashes[v].encode() for v in internals),*(v.encode() for v in external)])).hexdigest()
    hashes[m]=digest
    log=x.out/(m+'.log'); stamp=x.out/(m+'.sha256'); output=x.out/(m+'.olean')
    if stamp.is_file() and stamp.read_text().strip()==digest and output.is_file():
        status[m]='passed'; save()
        return True
    stamp.unlink(missing_ok=True)
    # Put no partially checked object on the import path of a later run.
    output.unlink(missing_ok=True)
    temp=x.out/('.'+m+'.olean.partial')
    temp.unlink(missing_ok=True)
    with x.lock.open('a') as lease, log.open('w') as L:
        fcntl.flock(lease,fcntl.LOCK_EX)
        deadline=time.monotonic()+x.stage_seconds
        while mem()<x.min_available_kib:
            if time.monotonic()>=deadline:
                status[m]='deferred-for-memory'; save()
                return False
            time.sleep(3)
        # Lean expects the .olean suffix for its output path.
        tmp=x.out/('.partial-'+m+'.olean')
        tmp.unlink(missing_ok=True)
        time0=time.monotonic()
        strict=subprocess.run(['timeout',str(x.stage_seconds),'lean','-j1',f'-M{x.lean_memory_mb}',
            '-DwarningAsError=true','-o',str(tmp),f.name],cwd=f.parent,env=env,stdout=L,stderr=L)
        print('strict exit',strict.returncode,'seconds',round(time.monotonic()-time0,3),file=L,flush=True)
        ok=strict.returncode==0
        if ok:
            tmp.replace(output)
            time0=time.monotonic()
            kernel=subprocess.run(['timeout',str(x.stage_seconds),'leanchecker','-v',m],
                cwd=x.out,env=env,stdout=L,stderr=L)
            print('kernel exit',kernel.returncode,'seconds',round(time.monotonic()-time0,3),file=L,flush=True)
            ok=kernel.returncode==0
    if ok:
        logtext=log.read_text()
        axioms=re.findall(r'depends on axioms: \[([^\]]*)\]',logtext)
        allowed={'propext','Classical.choice','Quot.sound'}
        ok=all(set(s.strip() for s in a.split(',') if s.strip())<=allowed for a in axioms)
        ok=ok and 'sorryAx' not in logtext and f'replaying {m}\n' in logtext
    if ok: stamp.write_text(digest+'\n')
    else: output.unlink(missing_ok=True)
    status[m]='passed' if ok else 'failed'
    save()
    return ok

for k in x.target: build(k)
print(json.dumps({k:status[k] for k in x.target},ensure_ascii=False))
raise SystemExit(0 if all(status[k]=='passed' for k in x.target) else 1)
