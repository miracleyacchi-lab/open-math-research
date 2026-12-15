"""Exact finite tests of the rational functions and direction products (not original tangent rank)."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'../h3_g39'))
from literal import rank_reduce,P
from math import gcd
import numpy as np
from random import Random
rng=Random(56026)
cnt=0;maxk=0
for n in range(2,13):
 for k in list(range(n+1,min(22,n+12)))+[31,37,50,61,79,101]:
  d=(k+n-1)//n
  avail=[];seen=set()
  for t in range(1,P):
   v=pow(t,d,P)
   if v not in seen:seen.add(v);avail.append(t)
  if len(avail)<k:continue
  for _ in range(3):
   tt=np.array(rng.sample(avail,k),dtype=np.int64)
   other=list(set(range(P))-set(tt.tolist()))
   rs=rng.sample(other,2*d-1);s=rs[:d-1];r=rs[d-1:2*d-2];aux=rs[-1]
   vals=[np.ones(k,dtype=np.int64)]
   for x,y in zip(s,r):vals.append(vals[-1]*(x-tt)%P*np.array([pow(int((y-z)%P),-1,P) for z in tt])%P)
   w=np.array([[pow(int(z),d*j,P) for z in tt] for j in range(n)],dtype=np.int64)
   X=np.array([u*v%P for u in vals for v in w])
   assert rank_reduce(X)[0]==k
   assert rank_reduce(np.array(vals))[0]==d
   # A chosen ordinary high direction, even into an auxiliary leaf, is nonzero.
   W=np.concatenate([np.zeros((1,k),dtype=np.int64),w])
   for h in range(n+1):
    for g in range(n+1):
     if h!=g:
      assert ((W[h]-W[g])%P).any()
      assert (((W[h]-W[g])*(aux-tt))%P).any()
   cnt+=1;maxk=max(maxk,k)
print('PASS rational-chain cases',cnt,'max k',maxk)
