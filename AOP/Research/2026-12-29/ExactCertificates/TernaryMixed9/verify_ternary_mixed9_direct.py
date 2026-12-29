#!/usr/bin/env python3
"""Independent direct character sum and determinant verification; uses literal factors from JSON."""
import sys,json,numpy as np
from verify_ternary_mixed9 import setup,require,dims,matrix
# Independent exact modular determinant from literal residues, with direct dot-product projection.
with open(sys.argv[1],encoding="utf-8") as f: cert=json.load(f)
A,E=setup(); exp=(np.arange(3**7)[:,None]//(3**np.arange(6,-1,-1)))%3
V=(E[:,None]//(3**np.arange(6,-1,-1)))%3
F=np.array([1,2,4])[(V@exp.T)%3]
B=[]
for P in cert['points']:
  Z=[]
  for x in A:
    f=np.stack([np.array(t)[x[:,j]] for j,t in enumerate(P)],axis=1)
    col=[np.prod(f,axis=1)%7]
    for i,d in enumerate(dims):
      a=np.prod(np.delete(f,i,axis=1),axis=1)%7
      col += [a*(x[:,i]==k) for k in range(1,d)]
    Z.append((F@np.stack(col,axis=1))%7)
  B.append(np.concatenate(Z))
Q=np.concatenate(B,axis=1)
require(np.array_equal(Q,matrix(cert['points'])),'full direct dot-product mismatch')
# Eliminate two independently selected square minors without using recorded pivot values.
for n,key in ((300,'floorDet'),(324,'ceilingDet')):
  X=Q[np.ix_(cert['rows'][:n],cert['columns'][:n])].astype(np.int64).copy()
  d=1
  for j in range(n):
    r=next(i for i in range(j,n) if X[i,j])
    if r!=j: X[[r,j]]=X[[j,r]]; d=-d
    z=int(X[j,j]); d=d*z%7
    a=(X[j+1:,j,None]*pow(z,-1,7))%7
    X[j+1:,j:]=(X[j+1:,j:]-a*X[j,j:])%7
  require(d==cert[key],key+' independent determinant mismatch')
  print('PASS full direct DFT all entries; square size',n,'det mod7',d)
