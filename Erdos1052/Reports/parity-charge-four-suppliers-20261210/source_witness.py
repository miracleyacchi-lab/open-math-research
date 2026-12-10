import json
from math import gcd,prod,isqrt
from pathlib import Path
from functools import cache
W={43:[(0,1549,1),(0,9547,1),(1549,31,1),(9547,31,1)],
44:[(0,9080418348371887359375390001,1),(9080418348371887359375390001,4540209174185943679687695001,1),(4540209174185943679687695001,31199796233,1),(31199796233,3,2)],
46:[(0,13,1),(0,5465713352000770660547109750601,1),(5465713352000770660547109750601,2732856676000385330273554875301,1),(2732856676000385330273554875301,13,1)],
52:[(0,51169,1),(51169,17,1),(17,3,2)],
58:[(0,13,1),(13,7,1),(0,1334402673828313149547634216455312875601,1),(1334402673828313149547634216455312875601,4093259735669672237876178578083781827,1),(4093259735669672237876178578083781827,7,1)],
61:[(0,3,1),(0,9029,1),(9029,3,1)],
67:[(0,11293772630057337854244300009061892827351888021,1),(11293772630057337854244300009061892827351888021,7717,1),(7717,17,1),(17,3,2)],
68:[(0,137,1),(137,3,1),(137,23,1),(23,3,1)],
73:[(0,3,1),(0,63554310563,1),(63554310563,3,1)],
74:[(0,9769,1),(9769,977,1),(977,3,1),(0,40849,1),(40849,43,1),(43,11,1),(11,3,1)],
79:[(0,3,1),(0,18251687,1),(18251687,3,1)]}
C=Path(__file__).with_name('source_witness.json')
P={int(p):a for p,a in json.loads(C.read_text())['prime'].items()}
@cache
def cert(p):
 assert p>=2
 if p<1000000:
  assert all(p%d for d in range(2,isqrt(p)+1));return
 fs=P[p];assert len({q for q,e,a in fs})==len(fs)
 F=prod(q**e for q,e,a in fs)
 assert (p-1)%F==0 and F*F>p
 for q,e,a in fs:
  assert 2<=q<p and e>=1 and 1<a<p
  cert(q)
  assert pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
for d,E in W.items():
 seen=set();cap={};conflict=False
 for p,q,w in E:
  assert p==0 or p in seen
  assert q not in (2,5);cert(q)
  n=5**d+1 if p==0 else p+1
  assert n%q**w==0 and w>=1
  cap[q]=cap.get(q,0)+w
  if cap[q]>1:conflict=True
  seen.add(q)
 assert conflict
 assert len(set((p,q) for p,q,w in E))==len(E)
 print(d,'excluded for all odd multiples; collision',[(p,c) for p,c in cap.items() if c>1])
for p in P:cert(p)
print('PASS',len(W),'infinite classes;',len(P),'recursive large prime certificates')
