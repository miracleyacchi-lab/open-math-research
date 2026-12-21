"""Finite-field diagnostic only: same frozen BAND pair/arm kernels."""
import hashlib, json, re
from pathlib import Path
import numpy as np
p=1009
pin='818247ae39623db5ccd19bcae0eea89db02f68d39104bcd451c330580cdc58cd'
path=Path('h3-publish-1445/CoordinateCandidate/BAND-coordinate-seed1.npz')
assert hashlib.sha256(path.read_bytes()).hexdigest()==pin
D=np.load(path)
H=D['local_H'] % p
lean_data=Path('h3-publish-1522/Mixed/BandMixedData1522.lean')
lean_src=lean_data.read_text()
tape=int(re.search(r'private def hTape : Nat := (0x[0-9a-fA-F]+)',lean_src).group(1),16)
assert all(((tape>>(10*i))%1024)%p == int(v) for i,v in enumerate(H.ravel()))
def reduce_mat(A, p=p):
    A=np.array(A,dtype='int64',copy=True)%p
    m,n=A.shape
    piv=[]
    for j in range(n):
        rr=len(piv)
        es=[i for i in range(rr,m) if A[i,j]]
        if not es: continue
        i=es[0]; A[[rr,i]]=A[[i,rr]]
        A[rr]=(A[rr]*pow(int(A[rr,j]),-1,p))%p
        fac=A[:,j].copy(); fac[rr]=0
        A=(A-fac[:,None]*A[rr])%p
        piv.append(j)
        if len(piv)==m: break
    return A,piv
def nullbasis(A,p=p):
    r,piv=reduce_mat(A,p); n=A.shape[1]
    free=[j for j in range(n) if j not in piv]
    N=np.zeros((n,len(free)),dtype='int64')
    N[free,np.arange(len(free))]=1
    N[piv,:]=-r[:len(piv),free]%p
    assert not np.any(A@N%p)
    return N,piv
# The paper's support only; use two fixed small integer coefficient pairs.
G=np.zeros((5,17),dtype='int64')
for i in range(15): G[i//3,i]=1
for z in range(5):
    for i in range(2):
        if max(10*i,4*z)<min(10*(i+1),4*(z+1)): G[z,15+i]=1+i+z
ranks=[]; Q=[]; selrows=[]
for z in range(5):
    T=H[3*z:3*z+3].transpose(1,0,2).reshape(34,30)
    Nz,q=nullbasis(T.T)
    Q.append(Nz.T)
    ranks.append(len(q));selrows.append(q)
assert ranks==[30]*5, ranks
C=np.concatenate([np.hstack([G[z,15+i]*(Q[z]@H[15+i]) for i in range(2)]) for z in range(5)])%p
CB,cp=reduce_mat(C)
R=np.concatenate([np.hstack([G[z,i]*H[i] for i in range(17)]) for z in range(5)])%p
RB,rp=reduce_mat(R)
A=dict(path=str(path),sha256=pin,p=p,labels=D['mark_labels'].tolist(),gamma=G.tolist(),private_ranks=ranks,
       private_selected_rows=selrows, private_quotients=[A.tolist() for A in Q],
       lean_h_source_sha256=hashlib.sha256(lean_src.encode()).hexdigest(),
       literal_H_equal_entries=H.size, reduced_rank=len(cp),reduced_shape=list(C.shape),reduced_mod=C.tolist(),direct_factored_rank=len(rp),
       direct_factored_shape=list(R.shape),numeric_only=True)
print(json.dumps(A,separators=(',',':')))
