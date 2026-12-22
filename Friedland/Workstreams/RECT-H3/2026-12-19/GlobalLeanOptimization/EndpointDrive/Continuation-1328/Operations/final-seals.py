#!/usr/bin/env python3
"""Seal all newly accepted members not yet included in prior custody batches."""
import collections,csv,json,subprocess,sys,hashlib
from pathlib import Path
r=Path.cwd().resolve(); d=r/'h3-publish-1328'
subprocess.run([sys.executable,str(d/'build-receipt-index.py')],check=True)
m={x['module'] for x in csv.DictReader((d/'METRICS.tsv').open(),delimiter='\t')}
rows=[x for l in (d/'Operations/EVENTS.jsonl').read_text().splitlines() if (x:=json.loads(l))['status']=='accepted']
a=collections.defaultdict(list)
for e in rows:
 if e['module'] not in m:a[e['lane']].append(e['module'])
cat={"root":"Relink","early":"Relink","spine":"Recovery","minor":"Central","roster":"Central","local":"G9","alloc":"G9","centered":"Relink"}
paths=[]
for lane,ns in sorted(a.items()):
 for i in range(0,len(ns),3):
  mods=ns[i:i+3]; name=f'Close-{lane}-{1+i//3:02}'
  subprocess.run([sys.executable,str(d/'Operations/make-seal.py'),name,*mods],check=True)
  file=d/'Seals'/f'{name}.tar.gz'
  sha=d/'Seals'/f'{name}.parts.sha256'
  with file.open('rb') as f,sha.open('w') as index:
   n=0
   while (chunk:=f.read(96000)):
    p=Path(str(file)+f'.part-{n:02}')
    p.write_bytes(chunk);rel=p.relative_to(d).as_posix();paths.append(rel)
    h=hashlib.sha256(chunk).hexdigest(); index.write(f'{h}  {rel}\n')
    n+=1
  paths.append(sha.relative_to(d).as_posix())
  for mod in mods:paths.append(f'Verified/{cat[lane]}/{mod}.lean')
subprocess.run([sys.executable,str(d/'build-receipt-index.py')],check=True)
assert len(list(csv.DictReader((d/'METRICS.tsv').open(),delimiter='\t')))==len(rows)
Path('/tmp/h3-1328-finish-seals.tsv').write_text('\n'.join(paths)+'\n')
