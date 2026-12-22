#!/usr/bin/env python3
"""Seal one independently accepted checkpoint (up to three receipts), without Lean rerun."""
import hashlib,io,json,sys,tarfile
from pathlib import Path
r=Path.cwd().resolve()
out=r/'h3-publish-1352'
q=r/'h3-dispatch-1352'
k,*name=sys.argv[1:]
assert 1<=len(name)<=3 and len(set(name))==len(name)
ev={e['module']:e for line in (q/'events.jsonl').read_text().splitlines() if (e:=json.loads(line))['status']=='accepted'}
sha=lambda x:hashlib.sha256(x).hexdigest()
mapping=dict(source='lean',object='olean',strict='strict.log',kernel='kernel.log',accepted='accepted',audit='audit-decls',guard='guard.tsv')
files={}; mods=[]
for m in name:
 e=ev[m]
 t=json.loads((q/'inbox'/f'{e["id"]}.json').read_text())
 p=Path(t['stage']).resolve(); assert p.is_relative_to(r)
 row={}
 for k1,v in mapping.items():
  n=f'{m}.{v}'; row[k1]=n; files[n]=(p/n).read_bytes()
 pin={n:h for h,n in (l.split() for l in files[row['accepted']].decode().splitlines())}
 assert all(sha(files[n])==h for n,h in pin.items())
 assert sha(files[row['source']])==e['source_sha256']==t['source_sha256']
 assert sha(files[row['object']])==e['object_sha256']
 mods.append(row)
 category={'root':'Relink','early':'Relink','spine':'Recovery','minor':'Central','roster':'Central','local':'G9','alloc':'G9','centered':'Relink'}[e['lane']]
 d=out/'Verified'/category; d.mkdir(parents=True,exist_ok=True); (d/row['source']).write_bytes(files[row['source']])
files['BATCH.json']=json.dumps(dict(modules=mods,sha256={n:sha(b) for n,b in files.items()}),indent=2).encode()
d=out/'Seals'; d.mkdir(exist_ok=True)
a=d/(k+'.tar.gz')
with tarfile.open(a,'w:gz',compresslevel=5) as z:
 for n,b in sorted(files.items()):
  i=tarfile.TarInfo(n);i.size=len(b);i.mtime=0;z.addfile(i,io.BytesIO(b))
raw=a.read_bytes()
print(a.relative_to(out),len(raw),sha(raw),','.join(name),sep='\t')
