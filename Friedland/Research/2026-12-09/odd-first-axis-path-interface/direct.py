#!/usr/bin/env python3
"""Cross-check using a single full reduced conormal matrix, not path recursion."""
from verify import allocation,kernel,rank
import numpy as np
import hashlib

a,m,p=17,18,1009
r,v,L,dims,pure,edges=allocation(a,m)
rng=np.random.default_rng(20261209*1000000+a*10000+m)
Y=rng.integers(1,997,(r,m),dtype=np.int64)
Z=rng.integers(1,997,(r,m),dtype=np.int64)
Xraw=rng.integers(1,997,(r,a),dtype=np.int64)
X=np.zeros_like(Xraw);off=0
for i,d in enumerate(dims):
    ids=pure[i]+(edges[i-1] if i else [])+(edges[i] if i<len(edges) else [])
    X[ids,off:off+d]=Xraw[ids,off:off+d]
    if d==2:
        X[ids,off]=1
        X[ids,off+1]=rng.choice(np.arange(1,997,dtype=np.int64),len(ids),replace=False)
    off+=d
H=np.stack([np.outer(y,z).ravel() for y,z in zip(Y,Z)])%p
K=kernel(H,p);assert K.shape==(m*m,v)
# Include every coordinate of both gradients (no dropping of coordinates).
C=K.reshape(m,m,v)
rows=[]
for x,y,z in zip(X,Y,Z):
    for j in range(m):
        g=z@C[j,:,:]%p
        rows.append(np.kron(x,g)%p)
    for k in range(m):
        g=y@C[:,k,:]%p
        rows.append(np.kron(x,g)%p)
M=np.stack(rows);rk=rank(M,p)
sha=hashlib.sha256(b''.join(t.astype('<i8').tobytes() for t in (X,Y,Z))).hexdigest()
print('FULL_REDUCED',a,m,p,'shape',M.shape,'rank',rk,'corank',a*v-rk,'sha',sha,flush=True)
assert rk==a*v
