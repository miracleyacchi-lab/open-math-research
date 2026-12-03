#!/usr/bin/env python3
"""Exact finite GF101 screening of sparse first-axis factors and Vandermonde second axis.
Not a general proof. Useful for searching a symbolic Cauchy-like construction.
"""
import numpy as np,random,json,time
from friedland_multi_residue_rank_budget_audit import values
from friedland_marked_rectangular_residue_one_global import rank_exact

def probe(n,t,s,kind,p=101,seed=20261202):
 v=values(n,t,s);a,b,c=v['shape'];r=v['r'];h=v['groups'];m=n+1
 rng=random.Random(seed)
 X=np.zeros((r,a),dtype=np.int64)
 for u in range(r):
  i=u%m
  if u>=m*h:
   X[u]=[rng.randrange(1,p) for _ in range(a)]
  else:
   alpha=rng.randrange(1,p)
   X[u,i]=1
   if kind=='cyclic':X[u,(i+1)%a]=alpha
   elif kind=='star':X[u,0]=(X[u,0]+alpha)%p
   elif kind=='twostep':X[u,(i+1)%a]=alpha;X[u,(i+2)%a]=rng.randrange(1,p)
   elif kind=='random':X[u]=[rng.randrange(1,p) for _ in range(a)]
   else:raise ValueError(kind)
 Y=np.array([[pow(u+1,j,p) for j in range(b)] for u in range(r)],dtype=np.int64)
 Z=np.zeros((r,c),dtype=np.int64)
 for g in range(h):
  for i in range(m):
   if i<n:Z[g*m+i,g*n+i]=1
   else:Z[g*m+i,g*n:g*n+n]=1
 for u in range(m*h,r):
  for k in range(c):Z[u,k]=rng.randrange(1,p)
 M=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int64)
 for u in range(r):
  off=u*(a+b+c);x=X[u];y=Y[u];z=Z[u]
  for k in np.flatnonzero(z):
   for j in range(b):M[(np.arange(a)*b+j)*c+k,off+np.arange(a)]=y[j]*z[k]%p
   for i in range(a):M[(i*b+np.arange(b))*c+k,off+a+np.arange(b)]=x[i]*z[k]%p
  for i in range(a):
   for j in range(b):M[(i*b+j)*c+np.arange(c),off+a+b+np.arange(c)]=x[i]*y[j]%p
 return {'n':n,'t':t,'s':s,'kind':kind,'shape':v['shape'],'rank':rank_exact(M,p),'need':len(M)}

if __name__=='__main__':
 for n,t,s in [(3,1,2),(4,1,2),(4,1,3),(4,2,2),(5,1,2),(5,1,4),(5,2,4)]:
  for kind in ('star','cyclic','twostep'):
   z=probe(n,t,s,kind)
   z['full']=z['rank']==z['need']
   print(json.dumps(z),flush=True)
