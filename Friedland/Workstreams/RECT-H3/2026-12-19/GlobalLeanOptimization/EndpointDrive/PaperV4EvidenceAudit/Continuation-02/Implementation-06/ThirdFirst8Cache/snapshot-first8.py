#!/usr/bin/env python3
"""Freeze the reachable first8 source and existing build objects. No recompilation."""
import hashlib,sys,re,tarfile
from pathlib import Path
from collections import OrderedDict
B=Path(sys.argv[1]).resolve()
R=B/'h3-durable-restart'; C=B/'h3-third-geometry-rehydrate'
G=B/'h3-g29-rehydrate'; L=B/'h3-band-rehydrate'; D=B/'h3-next-physical'/'ThirdGap'
P=B/'h3-restored-v4'
out=Path(sys.argv[2]); out.mkdir(parents=True,exist_ok=True)
dirs=[D,C,R/'ThirdGap160',R,G/'src',L/'src']
objs=[C/'obj',R/'obj',G/'obj',L/'obj']
done={}; external=set(); active=set(); files=OrderedDict()
def put(p):
 if p.is_file(): files[p.relative_to(B).as_posix()]=p
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def visit(n):
 if n in done or n in external:return
 if n in active:raise ValueError(f'cyclic import: {n}')
 s=next((x/(n+'.lean') for x in dirs if (x/(n+'.lean')).is_file()),None)
 if not s:external.add(n);return
 active.add(n)
 for chunk in re.findall(r'^import\s+([^\n]+)',s.read_text(),re.M):
  for m in chunk.split('--',1)[0].split():visit(m)
 o=next((x/(n+'.olean') for x in objs if (x/(n+'.olean')).is_file()),None)
 active.remove(n)
 done[n]=(s,o)
 put(s)
 if o:put(o)
 for d in [C/'log',G/'log']:
  for f in sorted(d.glob(n+'.*log')):put(f)
visit('ThirdGridFirst8Actual')
for p in [C/'restore_geom.sh',C/'module-order.txt',C/'GEOMETRY-SHA256.tsv',C/'RESTORE-ORDER-CORRECTED.log',D/'replay-first8.sh',D/'first8-recipe.txt',R/'replay_unit.py',P/'lean-toolchain',P/'lake-manifest.json']:
 put(p)
(out/'CLOSURE.tsv').write_text('module\tsource\tsource_sha256\tobject\tobject_sha256\tstatus\n'+''.join(f'{n}\t{s.relative_to(B)}\t{h(s)}\t'+
 (f'{o.relative_to(B)}\t{h(o)}\tcache-not-certificate' if o else '-\t-\tmissing-build-object')+'\n' for n,(s,o) in done.items()))
(out/'EXTERNAL.txt').write_text('\n'.join(sorted(external))+'\n')
(out/'SHA256SUMS').write_text(''.join(f'{h(p)}  {n}\n' for n,p in files.items()))
with tarfile.open(out/'third-first8-cache.tar','w') as t:
 for n,p in files.items():t.add(p,arcname=n)
 for n in ('CLOSURE.tsv','EXTERNAL.txt','SHA256SUMS'):t.add(out/n,arcname=n)
print('source',len(done),'cached',sum(o is not None for _,o in done.values()),'external',len(external))
