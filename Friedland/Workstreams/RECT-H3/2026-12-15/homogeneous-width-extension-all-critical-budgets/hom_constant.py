"""Homogeneous width-block exact rank, genuine normalized derivative differences."""
import numpy as np
from field import kernel,fast_rank,P
from math import gcd
def mm(A,B):
 assert A.shape[-1]*(P-1)**2 < 2**53
 return (A.astype(float)@B.astype(float)).astype(np.int64)%P
def rank(v,u,seed):
 a=5;b=5*v;m=3*v-u;K=2*v+u;T=[v-u]*2+[u]*3
 rng=np.random.default_rng(seed)
 Y=[rng.integers(P,size=(b,m),dtype=np.int64) for h in range(a)]
 V=[np.tile(rng.integers(P,size=(1,a),dtype=np.int64),(m,1)) for h in range(a)]
 C=[np.zeros((s,a),dtype=np.int64) for s in T]
 Z=[rng.integers(P,size=(s,v),dtype=np.int64) for s in T]
 Pj=[kernel(y.T).T for y in Y];Q=[kernel(z) for z in Z]
 assert all(p.shape==(K,b) for p in Pj) and all(q.shape==(v,v-s) for q,s in zip(Q,T))
 py=[[mm(pg,y) for y in Y] for pg in Pj]
 zz=[[mm(z,q) for z in Z] for q in Q]
 rows=[]
 for h in range(a):
  for i in range(T[h]):
   parts=[]
   for g in range(a):
    if g==h:parts.append(np.zeros((m,K*(v-T[g])),dtype=np.int64));continue
    x=np.einsum('jk,l->jkl',py[g][h].T,zz[g][h][i]).reshape(m,-1)%P
    x=x*(V[h][:,g]-C[h][i,g])[:,None]%P
    parts.append(x)
   rows.append(np.concatenate(parts,axis=1))
 D=np.concatenate(rows,axis=0);assert D.shape==(m*K,m*K)
 return fast_rank(D),len(D)
if __name__=='__main__':
 import sys
 for v in range(5,int(sys.argv[1])+1):
  for u in range(2,(v-1)//2+1):
   if gcd(v,u)!=1:continue
   seed=580000+100*v+u
   r,d=rank(v,u,seed)
   print(v,u,seed,r,d, 'PASS' if r==d else 'FAIL',flush=True)
