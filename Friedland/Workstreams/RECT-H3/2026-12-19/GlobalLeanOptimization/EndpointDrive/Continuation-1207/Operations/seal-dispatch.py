#!/usr/bin/env python3
"""Seal a stopped guarded dispatcher without revalidating accepted theorems."""
import collections, hashlib, io, json, re, statistics, sys, tarfile
from pathlib import Path
q,out = map(Path,sys.argv[1:])
def sha(b): return hashlib.sha256(b).hexdigest()
def bytes_tar(dst,fs):
    with tarfile.open(dst,'w:gz',compresslevel=5) as a:
        for n,b in sorted(fs.items()):
            i=tarfile.TarInfo(n); i.size=len(b); i.mtime=0
            a.addfile(i,io.BytesIO(b))
events=[json.loads(l) for l in (q/'events.jsonl').read_text().splitlines()]
result={e['id']:e for e in events if e['status']!='dispatched'}
started={e['id']:e for e in events if e['status']=='dispatched'}
if set(started)-set(result): raise ValueError('stop and drain dispatcher before sealing')
groups=collections.defaultdict(list); pending=collections.defaultdict(dict)
plan=[]; source_seen=set()
for path in sorted((q/'inbox').glob('*.json')):
    d=json.loads(path.read_text()); x=result.get(path.stem,{})
    name=d['module']; lane=d['lane']; stage=Path(d['stage'])
    ft={k:(stage/f'{name}.{f}') for k,f in {
       'source':'lean','object':'olean','strict':'strict.log','kernel':'kernel.log',
       'accepted':'accepted','audit':'audit-decls','guard':'guard.tsv'}.items()}
    source=ft['source']; sh=sha(source.read_bytes()) if source.is_file() else None
    state=x.get('status','not-dispatched'); accepted=state=='accepted'
    if accepted:
        assert sh==d['source_sha256']==x['source_sha256'],path
        raw=ft['accepted'].read_bytes()
        pins=dict((n,h) for h,n in (l.split(maxsplit=1) for l in raw.decode().splitlines()))
        for k in ('source','object','strict','kernel'): assert sha(ft[k].read_bytes())==pins[ft[k].name],ft[k]
        assert x['object_sha256']==pins[name+'.olean'],path
        if name in source_seen: raise ValueError('duplicate accepted module '+name)
        source_seen.add(name)
        groups[lane].append((name,ft,d,x))
    else:
        dst=pending[lane]
        # Preserve the exact current bytes only when distinct from an accepted revision.
        for k in ('source','audit','strict','kernel','guard'):
            p=ft[k]
            if p.is_file(): dst[f'{path.stem}/{p.name}']=p.read_bytes()
        l=q/'log'/f'{path.stem}.log'
        if l.is_file(): dst[f'{path.stem}/{name}.dispatch.log']=l.read_bytes()
    p={'ticket':path.stem,'lane':lane,'module':name,'candidate_source_sha256':sh,'ticket_source_sha256':d.get('source_sha256'),'declared_deps':d.get('deps',[]),'status':state,'priority':d.get('priority')}
    if state=='not-dispatched':
        gated=[dep for dep in d.get('deps',[]) if not (stage/f'{dep}.accepted').is_file()]
        p.update(resume='blocked' if gated else 'ready-at-cutoff',gated_by=gated)
    else: p.update(x)
    plan.append(p)
(out/'Seals').mkdir(exist_ok=True); (out/'Operations').mkdir(exist_ok=True)
verify=[]
for lane, rows in sorted(groups.items()):
    for j in range(0,len(rows),3):
        f={}; mod=[]
        for name,ft,_,_ in rows[j:j+3]:
            f.update((p.name,p.read_bytes()) for p in ft.values() if p.is_file())
            mod.append({k:p.name for k,p in ft.items() if p.is_file()})
            verify.append(str(ft['accepted']))
        b={'modules':mod,'sha256':{n:sha(v) for n,v in f.items()}}
        f['BATCH.json']=json.dumps(b,ensure_ascii=False,indent=2).encode()
        bytes_tar(out/'Seals'/f'{lane}-{1+j//3:02}.tar.gz',f)
for lane, f in sorted(pending.items()):
    if f: bytes_tar(out/'Operations'/f'{lane}-not-accepted.tar.gz',f)
(out/'Operations'/'TICKET-STATUS.json').write_text(json.dumps(plan,ensure_ascii=False,indent=2)+'\n')
# local absolute path list is only for the header reader; omit from public checkpoint
(out/'Operations'/'accepted-paths.local').write_text('\n'.join(sorted(verify))+'\n')
(out/'Operations'/'EVENTS.jsonl').write_bytes((q/'events.jsonl').read_bytes())
stats=dict(dispatched=len(started),accepted_by_lane={k:len(v) for k,v in groups.items()},states=dict(collections.Counter(x['status'] for x in plan)),
           external_wait_event_sum_s=round(sum(x.get('external_wait_s',0) for x in result.values()),3),
           guard_hold_sum_s=round(sum(x.get('hold_s',0) for x in result.values()),3),
           median_queue_ready_s=round(statistics.median(x['queue_s'] for x in result.values() if 'queue_s' in x),3))
(out/'Operations'/'QUEUE-SUMMARY.json').write_text(json.dumps(stats,ensure_ascii=False,indent=2)+'\n')
print(json.dumps(stats,ensure_ascii=False))
