from pathlib import Path
from hashlib import sha256
import sys,json,numpy as np
p=1009
f=np.load(sys.argv[1])
tags=f['labels8'][:14]
L=f['relation2'].astype(np.int64)
K=[f[f'local_basis8_{j}'].astype(np.int64) for j in range(14)]
A=np.concatenate([np.einsum('d,ij->dij',L[:,j],b).reshape(114,8) for j,b in enumerate(K)],axis=1)%p
def rref(a):
 a=a.copy()%p; m,n=a.shape;k=0;piv=[]
 for c in range(n):
  if k==m: break
  ix=np.flatnonzero(a[k:,c])
  if not ix.size: continue
  s=k+ix[0];a[[k,s]]=a[[s,k]]
  a[k,c:]=a[k,c:]*pow(int(a[k,c]),-1,p)%p
  a[:,c:]=(a[:,c:]-np.outer(a[:,c]*(np.arange(m)!=k),a[k,c:]))%p
  piv.append(c); k+=1
 return a,piv
_,rows=rref(A.T)
out=dict(labels=tags.tolist(),input_sha256=sha256(Path(sys.argv[1]).read_bytes()).hexdigest(),
         rows=rows,rank=len(rows),shape=list(A.shape),reused_local_kernels=14)
print(json.dumps(out))
if len(rows)==112:
 S=A[rows]; I=np.eye(112,dtype=np.int64)
 U,js=rref(np.concatenate([S,I],axis=1)); inv=U[:,112:]
 assert np.array_equal(inv@S % p,I)
 np.savez_compressed(sys.argv[2],selected=A[rows].astype(np.uint16),
    inverse=inv.astype(np.uint16),rows=np.array(rows,dtype=np.uint16),labels=tags)
