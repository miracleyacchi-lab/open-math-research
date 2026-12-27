from pathlib import Path as P
import json,sys,hashlib,tarfile
archive,base,out=map(P,sys.argv[1:4]);h=lambda b:hashlib.sha256(b).hexdigest();out.mkdir(exist_ok=True,parents=True)
with tarfile.open(archive)as t:
 for row in t.extractfile('SHA256SUMS').read().decode().splitlines():
  a,n=row.split('  ',1);assert h(t.extractfile(n).read())==a
 v=json.load(t.extractfile('compact-owner-source-map.json'));checks=json.load(t.extractfile('exact-source-SHA256.json'));mapping=v['currentUnissuedVariants']
 for n,m in mapping.items():
  assert n.isalnum()and m.isalnum()
  if n==v['originalModule']:raw=t.extractfile('delta/'+m+'.lean').read()
  else:
   f=base/'selected'/(n+'.lean');src=f.read_text();raw='\n'.join('import '+mapping.get(l[7:],l[7:])if l.startswith('import ') else l for l in src.split('\n')).encode()
  assert h(raw)==checks[m],m;dest=out/(m+'.lean')
  if dest.exists():assert dest.read_bytes()==raw
  else:dest.write_bytes(raw)
 print(len(checks),sum((out/(n+'.lean')).stat().st_size for n in checks),'exact recovered source variants; not a proof recheck')
