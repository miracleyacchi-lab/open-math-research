#!/usr/bin/env python3
"""Exact GF101 experiments with simple deterministic three-sparse short factors,
Vandermonde long factors. Candidate symbolic constructions only, not proof.
"""
import random,json,sys
import numpy as np
from friedland_multi_residue_rank_budget_audit import values
from friedland_marked_rectangular_residue_one_global import rank_exact

def run(n,t,s,mode,p=101):
 d=values(n,t,s);a,b,c=d['shape'];r=d['r'];h=d['groups'];m=n+1
 X=np.zeros((r,a),dtype=np.int64)
 for u in range(r):
  i=u%m;g=u//m;lam=u+1
  if u>=m*h:X[u]=[j+1 for j in range(a)];continue
  if mode==1:alpha=lam;beta=lam*lam
  elif mode==2:alpha=2*lam;beta=lam+1
  elif mode==3:alpha=g+1;beta=(g+1)**2
  elif mode==4:alpha=g+i+1;beta=(g+i+1)**2
  elif mode==5:alpha=lam;beta=lam+3
  elif mode==6:alpha=(g+1)*(i+1);beta=(g+1)**2*(i+1)
  else:raise ValueError(mode)
  X[u,i]=(X[u,i]+1)%p
  X[u,(i+1)%a]=(X[u,(i+1)%a]+alpha)%p
  X[u,(i+2)%a]=(X[u,(i+2)%a]+beta)%p
 Y=np.array([[pow(u+1,j,p) for j in range(b)] for u in range(r)],dtype=np.int64)
 Z=np.zeros((r,c),dtype=np.int64)
 for g in range(h):
  for i in range(m):
   if i<n:Z[g*m+i,g*n+i]=1
   else:Z[g*m+i,g*n:g*n+n]=1
 rng=random.Random(20261202)
 for u in range(m*h,r):
  for k in range(c):Z[u,k]=rng.randrange(1,p)
 A=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int64)
 for u in range(r):
  off=u*(a+b+c);x=X[u];y=Y[u];z=Z[u]
  for k in np.flatnonzero(z):
   for j in range(b):A[(np.arange(a)*b+j)*c+k,off+np.arange(a)]=y[j]*z[k]%p
   for i in range(a):A[(i*b+np.arange(b))*c+k,off+a+np.arange(b)]=x[i]*z[k]%p
  for i in range(a):
   for j in range(b):A[(i*b+j)*c+np.arange(c),off+a+b+np.arange(c)]=x[i]*y[j]%p
 return {'n':n,'t':t,'s':s,'mode':mode,'rank':int(rank_exact(A,p)),'need':len(A)}

if __name__=='__main__':
 for n,t,s in [(3,1,2),(4,1,2),(4,1,3),(4,2,2),(5,1,2),(5,1,4),(5,2,4)]:
  for mode in range(1,7):
   z=run(n,t,s,mode)
   z['full']=z['rank']==z['need']
   print(json.dumps(z),flush=True)
