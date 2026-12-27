"""Usage: python restore.py cold-snapshot.tar.xz directory-of-original-immutable-deltas fresh-dir
Restores original unmodified source files only; never executes an archived command or replaces different bytes.
Success is NOT a Lean compile, kernel pass, H3 proof, or full offline total restoration."""
from pathlib import Path as P
import json,hashlib,tarfile,re,sys
snap,store,dest=map(P,sys.argv[1:4]);dest.mkdir(exist_ok=True,parents=True);h=lambda b:hashlib.sha256(b).hexdigest()
def save(k,b):
 assert not P(k).is_absolute()and '..'not in P(k).parts
 f=dest/k;assert f.resolve().is_relative_to(dest.resolve());f.parent.mkdir(exist_ok=True,parents=True)
 if f.exists():assert f.read_bytes()==b,('different source at destination',f)
 else:f.write_bytes(b)
with tarfile.open(snap)as t:
 for row in t.extractfile('SHA256SUMS').read().decode().splitlines():
  s,k=row.split('  ',1);assert h(t.extractfile(k).read())==s,k
 doc=json.load(t.extractfile('original-work-list.json'));frozen={}
 for fn,sha in doc['upstreamSourceArchives'].items():
  f=store/fn;assert f.exists(),('fetch the indexed upstream archive',fn,sha);assert h(f.read_bytes())==sha
  frozen[fn]=tarfile.open(f)
 try:
  for e in doc['sourceUnits']:
   n=e['module'];assert re.fullmatch('[A-Za-z0-9_]+',n);a=e['from'];rr=t if a['archive']=='this'else frozen[a['archive']]
   data=rr.extractfile(a['member']).read();assert h(data)==e['sourceSHA256'],n;save('selected/'+n+'.lean',data)
 finally:
  for ff in frozen.values():ff.close()
 for k in t.getnames():
  if k.startswith('procedures/')or k in ['original-work-list.json','queue-at-snapshot.json','proof-evidence-at-snapshot.tsv','README.ja.txt']:save(k,t.extractfile(k).read())
print('source-only restoration',len(doc['sourceUnits']),len(frozen),'upstream archives; no Lean execution or source overwrite')
