#!/usr/bin/env python3
"""Controlled exact GF101 probe: impose a Vandermonde curve on only one factor.
The other factor remains generic. This is a heuristic specialization screen.
"""
import numpy as np,random,json,time
from friedland_multi_residue_rank_budget_audit import values
from friedland_marked_rectangular_residue_one_global import rank_exact

def run(n,t,s,curve='x',p=101,seed=20261202):
 d=values(n,t,s);a,b,c=d['shape'];h=d['groups'];r=d['r'];m=n+1
 rng=random.Random(seed)
 X=np.array([[rng.randrange(1,p) for _ in range(a)] for _ in range(r)],dtype=np.int64)
 Y=np.array([[rng.randrange(1,p) for _ in range(b)] for _ in range(r)],dtype=np.int64)
 for u in range(r):
  if curve=='x':X[u]=[pow(u+1,i,p) for i in range(a)]
  elif curve=='y':Y[u]=[pow(u+1,j,p) for j in range(b)]
 Z=np.zeros((r,c),dtype=np.int64)
 for g in range(h):
  for i in range(m):
   if i<n:Z[g*m+i,g*n+i]=1
   else:Z[g*m+i,g*n:g*n+n]=1
 for idx in range(m*h,r):
  for k in range(c):Z[idx,k]=rng.randrange(1,p)
 A=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int64)
 for u in range(r):
  off=u*(a+b+c)
  x=X[u];y=Y[u];z=Z[u]
  for k in np.flatnonzero(z):
   for j in range(b):A[(np.arange(a)*b+j)*c+k,off+np.arange(a)]=y[j]*z[k]%p
   for i in range(a):A[(i*b+np.arange(b))*c+k,off+a+np.arange(b)]=x[i]*z[k]%p
  for i in range(a):
   for j in range(b):A[(i*b+j)*c+np.arange(c),off+a+b+np.arange(c)]=x[i]*y[j]%p
 rank=rank_exact(A,p)
 return {'n':n,'t':t,'s':s,'curve':curve,'shape':d['shape'],'r':r,'rows':A.shape[0],'rank':rank,'full':rank==A.shape[0]}

if __name__=='__main__':
 for n,t,s in [(3,1,2),(4,1,2),(4,1,3),(4,2,2),(5,1,2),(5,1,4),(5,2,4)]:
  for curve in ('x','y'):
   print(json.dumps(run(n,t,s,curve)),flush=True)
