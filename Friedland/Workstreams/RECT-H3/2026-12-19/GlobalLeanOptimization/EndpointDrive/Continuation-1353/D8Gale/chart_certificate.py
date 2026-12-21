"""Generate actual small-pivot chart credentials. Numerical, not Lean."""
from pathlib import Path
from hashlib import sha256
import json, sys, numpy as np
f=np.load(sys.argv[1]); p=1009
X=f['raw_x'].astype(np.int64);Y=f['raw_y'].astype(np.int64)
N=f['pair_basis'].astype(np.int64); n=N.reshape(13,38,57)
def elim(a, split=None):
 a=a.copy()%p; m,k=a.shape; pos=0; piv=[]
 for c in range(k if split is None else split):
  if pos==m: break
  ix=np.flatnonzero(a[pos:,c])
  if not len(ix): continue
  s=pos+ix[0];a[[pos,s]]=a[[s,pos]]
  a[pos,c:]=a[pos,c:]*pow(int(a[pos,c]),-1,p)%p
  a[:,c:]=(a[:,c:]-np.outer(a[:,c]*(np.arange(m)!=pos),a[pos,c:]))%p
  piv.append(c);pos+=1
 return a,piv
def certificate(A,B):
 m,k=A.shape; I=np.eye(m,dtype=np.int64)
 a,cols=elim(np.concatenate([A,I],axis=1),k)
 assert len(cols)==m
 inv=a[:,k:]
 free=sorted(set(range(k))-set(cols))
 assert np.array_equal(inv@A[:,cols]%p,I)
 assert np.array_equal(B[free],np.eye(k-m,dtype=np.int64))
 assert np.array_equal(B[cols],(-inv@A[:,free])%p)
 return dict(cols=np.array(cols,dtype=np.uint16),free=np.array(free,dtype=np.uint16),
             pivot=A[:,cols].astype(np.uint16),left_inverse=inv.astype(np.uint16),
             free_matrix=A[:,free].astype(np.uint16))
P=(X[:,:,None]*Y[:,None,:]).reshape(437,494)%p
out={'pair_'+k:v for k,v in certificate(P,N).items()}
for z,i in enumerate(f['labels8']):
 C=np.concatenate([np.einsum('ijk,j->ik',n,Y[i])[1:],
                   np.einsum('ijk,i->jk',n,X[i])[1:]])%p
 out.update({f'c{z}_'+k:v for k,v in certificate(C,f[f'local_basis8_{z}'].astype(np.int64)).items()})
np.savez_compressed(sys.argv[2],**out)
print(json.dumps(dict(input_sha=sha256(Path(sys.argv[1]).read_bytes()).hexdigest(),
 output_sha=sha256(Path(sys.argv[2]).read_bytes()).hexdigest(),
 pair_rank=437,local_pivots=57,local_rank=49,untested_in_Lean=True)))
