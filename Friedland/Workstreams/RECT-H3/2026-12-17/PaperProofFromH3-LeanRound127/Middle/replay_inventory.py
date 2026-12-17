"""Find exact old terminal source copies and object matches. No fake imports."""
from collections import defaultdict
from pathlib import Path
from hashlib import sha256
import csv,os,subprocess,sys
repo=sys.argv[1]
here=Path(__file__).resolve().parent
rev='76144e3301b495a64930ed9e505623ee345565ef'
base='Friedland/Workstreams/RECT-H3/2026-12-16/paper'
use={}
objects={}
for suffix,out in [('SOURCE',use),('OBJECT',objects)]:
 for row in (here/('archive-INTERFACE_'+suffix+'_SHA256')).read_text().splitlines():
  digest,name=row.split(); out[name]=digest
def g(*a):return subprocess.check_output(['git','-C',repo,*a])
paths=defaultdict(list)
for row in g('ls-tree','-r',rev,'--',base).decode().splitlines():
 left,fn=row.split('\t',1); q=Path(fn).name
 if q in use:paths[q].append((left.split()[2],fn))
cache={}
for name,h in use.items():
 found=[]
 for oid,fn in paths[name]:
  if oid not in cache: cache[oid]=sha256(g('cat-file','blob',oid)).hexdigest()
  if cache[oid]==h:found.append(fn)
 assert found,name
 print(name,len(found),found[0],sep='\t')
if len(sys.argv)>2:
 objdirs=[Path(x) for x in sys.argv[2:]]
 targets=['MidLowerResult.olean','NarrowFinal28.olean','U35Final.olean','MiddleFinal28.olean']
 for n in targets:
  present=[p/n for p in objdirs if (p/n).exists()]
  print('object',n,len(present),sum(sha256(f.read_bytes()).hexdigest()==objects[n] for f in present),sep='\t')
 print('Object availability covers the supplied search paths only.')
