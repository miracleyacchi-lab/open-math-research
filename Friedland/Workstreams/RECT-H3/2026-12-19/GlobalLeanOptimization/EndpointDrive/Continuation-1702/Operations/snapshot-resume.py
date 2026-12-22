#!/usr/bin/env python3
"""Record actual dispatcher states after stop/drain; freeze only non-accepted exact candidates."""
import collections, hashlib, io, json, tarfile, sys
from pathlib import Path
q, out = map(Path, sys.argv[1:3])
e=[json.loads(line) for line in (q/'events.jsonl').read_text().splitlines()]
states={x['id']:x for x in e if x['status']!='dispatched'}
active={x['id'] for x in e if x['status']=='dispatched'}-set(states)
assert not active,active
assert (q/'STOP').exists()
pending=collections.defaultdict(dict)
rows=[]
for p in sorted((q/'inbox').glob('*.json')):
 t=json.loads(p.read_text()); d=Path(t['stage']); m=t['module']; s=states.get(p.stem,{})
 src=d/(m+'.lean')
 cur=hashlib.sha256(src.read_bytes()).hexdigest() if src.is_file() else None
 row=dict(ticket=p.stem,module=m,lane=t['lane'],candidate_source_sha256=cur,
           ticket_source_sha256=t.get('source_sha256'),deps=t.get('deps',[]),priority=t.get('priority'),
           status='not-dispatched',gated_by=[dep for dep in t.get('deps',[]) if not (d/(dep+'.accepted')).is_file()])
 row.update(s);rows.append(row)
 # Copy candidate only if it is still the exact submitted bytes, and no subsequent attempt accepted it.
 matched=cur==t.get('source_sha256')
 if row['status'] not in ('accepted','already-accepted') and not (d/(m+'.accepted')).is_file():
  if matched and src.is_file():
   pending[t['lane']][p.stem+'/'+src.name]=src.read_bytes()
   for extra in [d/(m+'.audit-decls')]:
    if extra.is_file(): pending[t['lane']][p.stem+'/'+extra.name]=extra.read_bytes()
  log=q/'log'/(p.stem+'.log')
  if log.is_file():pending[t['lane']][p.stem+'/dispatch.log']=log.read_bytes()
  # Some failed phases have only phase logs; avoid attaching logs for a later source revision.
  if matched and row['status']=='not-accepted':
   for extra in [d/(m+'.strict.log'),d/(m+'.kernel.log')]:
    if extra.is_file(): pending[t['lane']][p.stem+'/'+extra.name]=extra.read_bytes()
out.mkdir(exist_ok=True)
for lane,items in pending.items():
 if not items:continue
 p=out/(lane+'-pending.tar.gz')
 with tarfile.open(p,'w:gz',compresslevel=5) as t:
  for n,b in sorted(items.items()):
   i=tarfile.TarInfo(n);i.size=len(b);i.mtime=0;t.addfile(i,io.BytesIO(b))
(out/'EVENTS.jsonl').write_bytes((q/'events.jsonl').read_bytes())
(out/'TICKET-STATUS.json').write_text(json.dumps(rows,ensure_ascii=False,indent=2)+'\n')
a=[i for i in states.values() if i['status']=='accepted']
m=dict(states=dict(collections.Counter(r['status'] for r in rows)),accepted_by_lane=dict(collections.Counter(i['lane'] for i in a)),
       wait_event_s=round(sum(i.get('external_wait_s',0) for i in states.values()),3),
       guarded_hold_s=round(sum(i.get('hold_s',0) for i in states.values()),3),
       warning='Event sums, not wall clock; rejected and unstarted never count as a checked theorem.')
(out/'QUEUE-SUMMARY.json').write_text(json.dumps(m,ensure_ascii=False,indent=2)+'\n')
print(json.dumps(m,ensure_ascii=False))
