#!/usr/bin/env python3
"""Test fully deterministic sparse/Vandermonde factors including shared z.
Original tensor GF101 tangent rank exact; finite only, not general theorem.
"""
import numpy as np,json
from friedland_multi_residue_rank_budget_audit import values
from friedland_marked_rectangular_residue_one_global import rank_exact

def run(n,t,s,zmode,p=101):
 d=values(n,t,s);a,b,c=d['shape'];r=d['r'];h=d['groups'];m=n+1
 X=np.zeros((r,a),dtype=np.int64)
 for u in range(r):
  i=u%m;lam=u+1
  if u>=m*h:X[u]=[j+1 for j in range(a)];continue
  X[u,i]+=1;X[u,(i+1)%a]+=lam;X[u,(i+2)%a]+=lam*lam
 X%=p
 Y=np.array([[pow(u+1,j,p) for j in range(b)] for u in range(r)],dtype=np.int64)
 Z=np.zeros((r,c),dtype=np.int64)
 for g in range(h):
  for i in range(m):
   if i<n:Z[g*m+i,g*n+i]=1
   else:Z[g*m+i,g*n:g*n+n]=1
 for u in range(m*h,r):
  v=u-m*h
  for k in range(c):
   g,k0=divmod(k,n)
   if zmode=='ones':z=1
   elif zmode=='power':z=pow(k+1,v+1,p)
   elif zmode=='modpoly':z=pow(g+1,v+1,p)*(k0+1)%p
   elif zmode=='mixed':z=pow(g+1,v+1,p)*pow(k0+2,(v%2)+1,p)%p
   elif zmode=='cyclic':z=int(k0==(v+g)%n)
   else:raise ValueError(zmode)
   Z[u,k]=z%p
 A=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int64)
 for u in range(r):
  off=u*(a+b+c);x=X[u];y=Y[u];z=Z[u]
  for k in np.flatnonzero(z):
   for j in range(b):A[(np.arange(a)*b+j)*c+k,off+np.arange(a)]=y[j]*z[k]%p
   for i in range(a):A[(i*b+np.arange(b))*c+k,off+a+np.arange(b)]=x[i]*z[k]%p
  for i in range(a):
   for j in range(b):A[(i*b+j)*c+np.arange(c),off+a+b+np.arange(c)]=x[i]*y[j]%p
 rank=int(rank_exact(A,p))
 return {'n':n,'t':t,'s':s,'zmode':zmode,'rank':rank,'rows':len(A),'full':rank==len(A)}

if __name__=='__main__':
 for n,t,s in [(3,1,2),(4,1,2),(4,1,3),(4,2,2),(5,1,2),(5,1,4),(5,2,4),(6,1,2)]:
  for zmode in ('ones','power','modpoly','mixed','cyclic'):
   print(json.dumps(run(n,t,s,zmode)),flush=True)
