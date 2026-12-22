#!/usr/bin/env python3
"""One project dispatcher. The existing per-module resource guard is unchanged."""
import csv, hashlib, json, os, pathlib, re, subprocess, time
R = pathlib.Path.cwd().resolve()
Q = R / 'h3-dispatch-1444'
T = R / 'h3-toolchain-0330'
guard = R / 'h3-publish-0330/Operations/guarded_verify.sh'
valid = re.compile(r'[A-Za-z0-9_]+\Z')
lanes = {'spine','early','roster','minor','alloc','local','centered','root'}
def digest(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def under(p):
    p = pathlib.Path(p).resolve()
    if not p.is_relative_to(R): raise ValueError('not in workspace')
    return p
def complete(s,m):
    p=s/f'{m}.accepted'
    if not p.is_file(): return False
    a=[r.split(maxsplit=1) for r in p.read_text().splitlines()]
    names=[f'{m}.{x}' for x in ('lean','olean','strict.log','kernel.log')]
    return len(a)==4 and all(len(r)==2 and r[1]==n and (s/n).is_file() and digest(s/n)==r[0] for r,n in zip(a,names))
def load(p):
    x=json.loads(p.read_text())
    m=x['module']
    if x['lane'] not in lanes or not valid.fullmatch(m):raise ValueError('bad lane or module')
    s=under(x['stage']); src=s/f'{m}.lean'; aud=s/f'{m}.audit-decls'
    if not src.is_file() or not aud.is_file() or not aud.read_text().strip(): raise ValueError('missing source/audit')
    if 'source_sha256' in x and digest(src)!=x['source_sha256']:raise ValueError('source SHA mismatch')
    paths=x['lean_path'].split(':')
    if not paths or any(not p or not pathlib.Path(p).is_absolute() for p in paths):
        raise ValueError('missing absolute LEAN_PATH')
    for t in paths:under(t)
    for d in x.get('deps',[]):
        if not valid.fullmatch(d):raise ValueError('bad dep')
    return x,s,m
def status(p,out):
    f=Q/'log'/f'{p.stem}.result.json'
    t=f.with_suffix('.tmp')
    t.write_text(json.dumps(out,ensure_ascii=False,sort_keys=True)+'\n')
    t.replace(f)
def event(p,row):
    f=Q/'events.jsonl'
    with f.open('a') as w:w.write(json.dumps({'id':p.stem,**row},sort_keys=True)+'\n')
prev_lane=None
while not (Q/'STOP').exists():
    candidates=[]
    for p in sorted((Q/'inbox').glob('*.json')):
        if (Q/'log'/f'{p.stem}.result.json').exists():continue
        try:
            x,s,m=load(p)
            if complete(s,m):
                o=dict(module=m,lane=x['lane'],status='already-accepted',t=time.time())
                status(p,o);event(p,o);continue
            if (s/f'{m}.olean').exists():raise ValueError('unaccepted object already exists; use audited K-only procedure or fresh stage')
            if not all(complete(s,d) for d in x.get('deps',[])):continue
            age=max(0,time.time()-p.stat().st_mtime)
            score=int(x.get('priority',20)) + (3 if prev_lane==x['lane'] else 0) - int(age//60)*2
            candidates.append((score,p.stat().st_mtime,p,x,s,m))
        except Exception as exc:
            o=dict(status='invalid-ticket',t=time.time(),reason=str(exc));status(p,o);event(p,o)
    if not candidates:time.sleep(0.7);continue
    _,submitted,p,x,s,m=min(candidates)
    dispatched=time.time()
    event(p,dict(status='dispatched',lane=x['lane'],module=m,t=dispatched))
    lp=x['lean_path']
    env={**os.environ,'H3_LEAN_SHARED_LOCK':str(T/'h3-lean.lock'),'LEAN_PATH':lp,'LEAN_KERNEL_PATH':lp}
    with (Q/'log'/f'{p.stem}.log').open('w') as f:
        v=subprocess.run(['bash',str(guard),str(T/'lean-4.33.1-linux/bin'),m,str(s)],stdout=f,stderr=subprocess.STDOUT,env=env)
    end=time.time()
    stamps={}
    gp=s/f'{m}.guard.tsv'
    if gp.is_file():
        for r in gp.read_text().splitlines():
            a=r.split('\t')
            if len(a)==2:stamps[a[0]]=float(a[1])
    o=dict(lane=x['lane'],module=m,status='accepted' if v.returncode==0 and complete(s,m) else
           ('not-entered' if 'entered' not in stamps else 'not-accepted'),
           returncode=v.returncode,t=end,queue_s=round(dispatched-submitted,3),attempt_s=round(end-dispatched,3),
           external_wait_s=round(stamps.get('entered',end)-stamps.get('queued',dispatched),3),
           hold_s=round(stamps.get('left',end)-stamps['entered'],3) if 'entered' in stamps else 0,
           source_sha256=digest(s/f'{m}.lean'))
    if o['status']=='accepted':o['object_sha256']=digest(s/f'{m}.olean')
    status(p,o);event(p,o)
    print(f"{m} {o['status']} queue={o['queue_s']} external={o['external_wait_s']} hold={o['hold_s']}",flush=True)
    prev_lane=x['lane']
