"""Seal exact accepted serial jobs and keep source-only pending jobs distinct."""
from pathlib import Path
from collections import defaultdict
import csv,gzip,hashlib,io,json,tarfile
R=Path.cwd();Q=R/'h3-dispatch-1057';D=R/'h3-publish-1057'
lock='h3-toolchain-0330/h3-lean.lock'
def sha(b):return hashlib.sha256(b).hexdigest()
def put(t,n,b):
 i=tarfile.TarInfo(n);i.size=len(b);i.mtime=0
 t.addfile(i,io.BytesIO(b))
def dump(p,data):p.write_text(json.dumps(data,ensure_ascii=False,indent=2,sort_keys=True)+'\n')
ops=D/'Operations'
events=[json.loads(s) for s in (Q/'events.jsonl').read_text().splitlines()]
results={d['id']:d for d in events if d['status']!='dispatched'}
groups=defaultdict(list);pending=[];tickets={}
for p in sorted((Q/'inbox').glob('*.json')):
 x=json.loads(p.read_text());m=x['module'];s=Path(x['stage'])
 rel=s.relative_to(R)
 def relative(lp):
  return ':'.join(str(Path(t).relative_to(R)) for t in lp.split(':'))
 fx={**x,'stage':str(rel),'lean_path':relative(x['lean_path'])}
 tickets[p.stem]=fx
 out=results.get(p.stem,{})
 if out.get('status')=='accepted':
  groups[x['lane']].append((p.stem,m,s,fx,out))
 else:pending.append((p.stem,m,s,fx,out))
dump(ops/'TICKETS.json',tickets)
(ops/'EVENTS.jsonl').write_bytes((Q/'events.jsonl').read_bytes())
A=D/'Seals';A.mkdir(exist_ok=True)
for lane,rows in groups.items():
 for l in range(0,len(rows),3):
  p=A/f'{lane}-{l//3+1:02d}.tar.gz'
  with p.open('wb') as w,gzip.GzipFile(filename='',mode='wb',fileobj=w,mtime=0) as z,tarfile.open(fileobj=z,mode='w') as t:
   h={}
   mod=[]
   for j,m,s,x,e in rows[l:l+3]:
    paths={k:f'{m}.{suf}' for k,suf in [('source','lean'),('object','olean'),('strict','strict.log'),('kernel','kernel.log'),('receipt','accepted'),('guard','guard.tsv'),('audit_targets','audit-decls')]}
    for n in paths.values():
     b=(s/n).read_bytes()
     h[n]=sha(b)
     put(t,n,b)
    assert h[paths['source']]==e['source_sha256'] and h[paths['object']]==e['object_sha256']
    for line in (s/paths['receipt']).read_text().splitlines():
     sum_,n=line.split(maxsplit=1);assert h[n]==sum_
    mod.append({**paths,'ticket':j,'replay':x})
   put(t,'BATCH.json',json.dumps({'baseline':'8b83ce6ee11fbbb11663cd1a94f751628792b1e1','modules':mod,'sha256':h,'local_profile':'original strict/audit/K 22/22/17, -j1 -M3350, 4450000 KiB memory floor','lock':lock},indent=2,sort_keys=True).encode())
with (A/'Pending-source-only.tar.gz').open('wb') as w,gzip.GzipFile(filename='',mode='wb',fileobj=w,mtime=0) as z,tarfile.open(fileobj=z,mode='w') as t:
 seen=set()
 for j,m,s,x,e in pending:
  for suf in ('lean','audit-decls','strict.log','kernel.log','guard.tsv'):
   p=s/f'{m}.{suf}'
   if p.is_file() and p not in seen:put(t,f'{j}/{p.name}',p.read_bytes());seen.add(p)
 put(t,'README.txt',b'Source-only drafts and rejected attempts. No accepted objects. EVENTS is the authoritative dispatch history. Some failed source files were edited later: they do not constitute exact failing sources unless their SHA matches the event.\n')
print(f'accepted={sum(map(len,groups.values()))}; pending or not accepted={len(pending)}')
