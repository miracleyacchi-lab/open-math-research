"""Small, bounded exact-search for the fixed-axis widening entrance only.
Reuses existing modular elimination; no time scaling or new Lean job.
"""
from pathlib import Path
from random import Random
from itertools import combinations
from time import monotonic
import sys,json
sys.path.insert(0, str(Path(__file__).resolve().parent/'pair40'))
from pair import system

def data(q,l,E,seed):
 r=q-5
 D=sorted(set(E)|{1,q-1});K=sorted(set(range(q))-set(D))
 if not set([0,2,q-2,l-1,l,l+1,r-1,r,r+1])<=set(K):return
 def band(w):return int(w>=l)+int(w>=r)
 def legal(e,k):
  return k not in (l,r) and all(x%q not in (l,r) and
    band(x%q)==band(k)+1-2*(x//q) for x in (e+k,e+k+1))
 must=[(e,k) for e in E for k in (2,q-2)]
 if not all(legal(e,k) for e,k in must):return
 opts=[(e,k) for e in E for k in K if k not in (2,q-2) and legal(e,k)]
 if len(opts)+len(must)<48:return
 rng=Random(seed);rng.shuffle(opts)
 X=[[1<<rng.randrange(4) for e in E] for i in range(2)]
 V=[[1<<rng.randrange(4) for m in range(q)] for i in range(2)]
 Z=[[1<<rng.randrange(4) for m in range(q)] for i in range(2)]
 for i in range(2):
  for s in (l,r):
   for m in (s-1,s,s+1):V[i][m]=1
 return dict(a=13,q=q,n=(q//2),H=l,E=list(E),K=K,D=D,c1=2,c2=q-2,X=X,V=V,Z=Z,must=must,opts=opts)

def main():
 rng=Random(3287419);t=monotonic();n=0;valid=0
 while monotonic()-t<4.2:
  n+=1
  q=rng.choice((29,31,33,35,37,39,41,43,45,47,51,55,61))
  l=rng.randrange(5,min(q-22,17));E=sorted(rng.sample(range(l+4,q-9),9))
  d=data(q,l,E,rng.randrange(1_000_000))
  if d is None: continue
  valid+=1
  f=system(d)
  if f is not None:
   d['free']=f;d.pop('must');d.pop('opts')
   Path('pair13seed43.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
   print('found candidate',q,l,E,n,valid);return 0
 print('no entry found',n,valid)
 return 2
if __name__=='__main__':raise SystemExit(main())
