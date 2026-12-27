import sys,hashlib,json,tarfile
from pathlib import Path as P
arc,bas,dst=map(P,sys.argv[1:]);H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(arc)as t:
 for l in t.extractfile('SHA256SUMS').read().decode().splitlines():
  h,n=l.split('  ',1);assert H(t.extractfile(n).read())==h
 v=json.load(t.extractfile('reconstruct-on-compact-source.json'))
 b=(bas/v['parent']).read_bytes();assert H(b)==v['parentSHA256'];a=b.decode().splitlines(keepends=True)
 for i,j,x in reversed(v['edits']):a[i:j]=x
 new=''.join(a).encode();assert H(new)==v['newSHA256'];dst.mkdir(exist_ok=True,parents=True);q=dst/v['new']
 if q.exists():assert q.read_bytes()==new
 else:q.write_bytes(new)
 print(len(new),H(new),'source only, no Lean execution')
