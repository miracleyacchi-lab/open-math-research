#!/usr/bin/env python3
"""Static source-header and byte-selection advisory, never a Lean verification."""
from pathlib import Path
from functools import lru_cache
from hashlib import file_digest
from collections import defaultdict
import re

B=Path(__file__).resolve().parent.parent
L=B/'h3-restored-v4'
T=B/'h3-recovery-tools/lean-4.33.1-linux'
D=B/'h3-publish-2232/PaperD8'
G=B/'h3-general-2232'
old=G/'STRICT-LEAN-PATH'
strict=[Path(x) for x in old.read_text().strip().split(':') if x]
kpath=[Path(x) for x in (G/'K-LEAN-PATH').read_text().strip().split(':') if x]
lib=[L/'.lake/build/lib/lean',*sorted((L/'.lake/packages').glob('*/.lake/build/lib/lean')),T/'lib/lean']
line=re.search(r'^export LEAN_PATH="([^"]+)"$',(D/'replay.sh').read_text(),re.M)[1]
dp=[Path(x) for x in line.replace('$B',str(B)).replace('$S',str(D)).split(':') if x]+lib
rp=strict+lib
kp=kpath+[T/'lib/lean']
aux=defaultdict(list)
dirs={D,G,B/'h3-publish-2232/Endpoints/Source',B/'h3-publish-2123/Endpoints/Source',
 B/'h3-publish-2018/Endpoints/Source',B/'h3-publish-2018/LatestFixed/Source',
 B/'h3-third-legacy-exact/src',B/'h3-g9-third-exact/src',
 B/'h3-sixone-eta-overlay/src',B/'h3-durable-restart/sealed',
 B/'h3-higher-cumulative-1920/canonical'}
dirs.update(Path(p).parent/'src' for p in dp+rp if p.name=='obj')
dirs.update(x for x in B.glob('h3-publish-*/PaperD8'))
dirs.update(x for x in B.glob('h3-publish-*/Representative'))
dirs.update(x for x in B.glob('h3-publish-*/Replay/D8Rank'))
dirs.update(x for x in B.glob('h3-publish-*/Verified/D8Local'))
dirs.update(x for x in B.glob('h3-publish-*/Verified/Case3aLow'))
dirs.update(x for x in B.glob('h3-publish-*/D8'))
dirs.update(B/t for t in ('h3-publish-1422/D8Factor','h3-publish-1445/CoordinateCandidate','h3-publish-1522/Arms','h3-publish-1353/D8Gale/Verified','h3-publish-1312/Verified/D8Packed'))
dirs.add(Path('/tmp/h3-d8-local-1159'))
for d in sorted(dirs):
 for f in d.glob('**/*.lean'):
  if not any('diagnostic' in q.lower() for q in f.parts):
   aux[f.stem].append(f)
packages=[L,*sorted((L/'.lake/packages').glob('*')),T/'src/lean',T/'src/lean/lake']
rx=re.compile(r'/-|-/|--[^\n]*|(?:public\s+|private\s+|meta\s+)*import(?:\s+all)?\s+([\w.]+)|\bprelude\b|\bmodule\b|[^\s]+')
def modulepath(m, ext):return Path(*m.split('.')).with_suffix(ext)
def first(m,path):
 f=modulepath(m,'.olean')
 return next((p/f for p in path if (p/f).is_file()),None)
@lru_cache(None)
def sha(f):
 with f.open('rb') as h:return file_digest(h,'sha256').hexdigest()
def source(m,path):
 f=modulepath(m,'.lean')
 q=first(m,path)
 if q is not None:
  opts=[q.with_suffix('.lean'),q.parent.parent/'src'/f]
  opts += [a for a in aux.get(m,()) if a.with_suffix('.olean').is_file()
           and sha(a.with_suffix('.olean'))==sha(q)]
  for o in opts:
   if o.is_file(): return o
 for d in packages:
  if (d/f).is_file():return d/f
 return next(iter(sorted(aux.get(m,()),key=lambda x:(x.parent!=D,len(x.parts),str(x)))),None)
@lru_cache(None)
def header(f):
 comment=0; imports=set(); prelude=False
 for a in rx.finditer(f.read_text(errors='replace')):
  t=a.group()
  if t=='/-':comment+=1
  elif t=='-/':comment-=1
  elif comment>0 or t.startswith('--'):continue
  elif a[1]:imports.add(a[1])
  elif t=='prelude':prelude=True
  elif t!='module':break
 if not prelude and f.stem not in ('Init','Prelude'):imports.add('Init')
 return imports
def close(root,path):
 stack=[root]; out={}
 while stack:
  m=stack.pop()
  if m in out:continue
  p=out[m]=source(m,path)
  if p:stack.extend(header(p))
 return out
paper=close('D8Plateau2232',dp)
official=close('OfficialBalancedQuotas2232',rp)
delta=[]; collision=[]
for m in sorted(paper):
 x=first(m,[Path(__file__).resolve().parent/'delta-regular']+rp)
 if x and first(m,[Path(__file__).resolve().parent/'delta-regular']+kp) is None:
  print('D8_K_REPLAY_ONLY',m,x,sha(x),sep='\t')

for m in sorted(paper):
 x=first(m,dp); y=first(m,kp) or first(m,rp)
 if y is not None and x is None:
  print('D8_SUPPLIED_BY_OFFICIAL_OBJECT',m,y,sha(y),sep='\t'); continue
 if x is None:print('D8_MISSING_OBJECT',m,paper[m] or '-',sep='\t'); continue
 if y is None:delta.append((m,x)); print('D8_ADDITIVE_OBJECT',m,x,sha(x),sep='\t')
 elif sha(x)!=sha(y):collision.append(m); print('D8_NAME_CONFLICT_UNRESOLVED', m,x,y,sha(x),sha(y), 'ROOT_HEADER' if m in official else 'ROOT_PATH_ONLY',sep='\t')
for label,ns in [('D8',paper),('ROOT',official)]:
 for m,p in ns.items():
  if p is None:print('UNKNOWN_SOURCE',label,m,first(m,dp if label=='D8' else rp) or '-',sep='\t')
for m in sorted(set(paper)&{'Mathlib','Mathlib.Tactic','Lean','Std'}):
 print('D8_UMBRELLA',m,[(n,str(p)) for n,p in paper.items() if p and m in header(p)],sep='\t')
print('ADVISORY',len(paper),len(official),len(set(paper)&set(official)),len(delta),len(collision),sep='\t')
