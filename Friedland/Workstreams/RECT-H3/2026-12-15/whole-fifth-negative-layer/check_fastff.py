"""Compare blocked exact modular kernels with direct modular elimination."""
import numpy as np
from fastff import kernel as blocked,P
def plain(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    r,c=A.shape; piv=[]
    for j in range(c):
        i=len(piv)
        n=np.flatnonzero(A[i:,j])
        if n.size==0:continue
        k=i+int(n[0])
        A[[i,k]]=A[[k,i]]
        A[i]=(A[i]*pow(int(A[i,j]),-1,P))%P
        z=A[:,j].copy();z[i]=0
        A=(A-z[:,None]*A[i])%P;piv.append(j)
        if len(piv)==r:break
    free=[j for j in range(c) if j not in piv]
    N=np.zeros((c,len(free)),dtype=np.int64)
    N[free]=np.eye(len(free),dtype=np.int64)
    N[piv]=-A[:len(piv),free]%P
    return N
rng=np.random.default_rng(8)
for m,n in [(1,3),(43,29),(31,32),(66,68),(90,55),(55,90),(202,183)]:
    for rank in [0,min(m,n)//2,min(m,n)]:
        A=rng.integers(0,P,(m,rank))@rng.integers(0,P,(rank,n))%P
        N=blocked(A)
        assert np.array_equal(plain(A),N) and not np.any(A@N%P)
print("21 exact modular kernel comparisons passed, including singular and rectangular matrices.")
