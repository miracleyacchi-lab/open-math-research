"""Exact GF(1009) reduced tall-extension rank, and integer allocation audit."""
import numpy as np
from collections import Counter
P=1009
def kernel(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    rows,cols=A.shape
    piv=[]
    for j in range(cols):
        k=len(piv)
        idx=np.flatnonzero(A[k:,j])
        if not len(idx):continue
        i=k+int(idx[0]); A[[i,k]]=A[[k,i]]
        A[k]=A[k]*pow(int(A[k,j]),-1,P)%P
        t=A[:,j].copy(); t[k]=0
        A=(A-t[:,None]*A[k])%P
        piv.append(j)
        if len(piv)==rows: break
    free=[j for j in range(cols) if j not in piv]
    V=np.zeros((cols,len(free)),dtype=np.int64)
    V[free]=np.eye(len(free),dtype=np.int64)
    V[piv]=-A[:len(piv),free]%P
    return V

def projected(n,N,t,seed):
    a=n+2
    mu=(n+t)//2
    l=mu+1
    m=t*N+l
    C=(m+n*t+t)//2
    assert 2*C==m+n*t+t
    h=m-C
    assert h+n*l>=N*t
    rng=np.random.default_rng(seed)
    Y=np.eye(n+2,dtype=np.int64)
    labels=rng.integers(0,P,(N,n,a))
    X=np.vstack([labels[:,:t].reshape(N*t,a),Y[:l]])
    nodes=np.arange(1,m+1,dtype=np.int64)
    V=np.ones((m,C),dtype=np.int64)
    for k in range(1,C):V[:,k]=V[:,k-1]*nodes%P
    G=rng.integers(0,P,(n+2,N))
    G[0]=0
    A=np.zeros((m+n*l,C+N*t),dtype=np.int64)
    A[:t*N,:C]=X[:t*N,-1,None]*V[:t*N]%P
    for i in range(l):
        A[t*N+i*(n+1)+n,:C]=V[t*N+i]
    for j in range(N):
        T=kernel(labels[j])
        assert T.shape==(a,2)
        Xp=X@T%P
        zero=[((j-k)%N)*t+u for k in range(n) for u in range(t)]
        Z=V[zero]
        O=np.zeros_like(Z)
        S=np.vstack([np.hstack([V*Xp[:,0,None],V*Xp[:,1,None]]),np.hstack([Z,O]),np.hstack([O,Z])])
        K=kernel(S)
        assert K.shape==(2*C,t)
        F=np.einsum("ab,bcd->acd",T,K.reshape(2,C,-1))%P
        E=np.einsum("mc,act->mat",V,F)%P
        J=slice(C+j*t,C+(j+1)*t)
        A[:t*N,J]=np.einsum("ma,a,mat->mt",X[:t*N,:n+1],G[:n+1,j],E[:t*N,:n+1,:])%P
        for i in range(l):
            row=t*N+i*(n+1)
            other=[k for k in range(n+1) if k!=i]
            A[row:row+n,J]=(G[other,j]-G[i,j])[:,None]*E[t*N+i,other,:]%P
            A[row+n,J]=-G[i,j]*E[t*N+i,-1,:]%P
    assert kernel(A).shape[1]==0
    return A.shape
def audit(n,t):
    mu=(n+t)//2;l=mu+1
    q=(n-3*t+2)//2
    k,r=divmod(q,t)
    assert q>=0 and l==(k+2)*t+r
    U=n-1-mu
    assert U>=0
    if r==0:return "exact"
    p=t//r
    M,w=divmod((n-1)*r,t)
    assert M*t+w-mu*r==U*r
    assert M==(3+2*k)*r+((2*r-3)*r)//t
    if p*M>=mu:return "single"
    assert p==1 and 3*r<=2*t and 2*mu<=3*M
    z=mu-M
    assert 2*z+(mu-3*z)==M
    u=t-r;v=r-u
    assert 1<=u<=t-r and 1<=v<=t-r
    return "triple"
counts=Counter()
for n in range(4,1001):
    for t in range(2+(n%2),(n+2)//3+1,2):
        counts[audit(n,t)]+=1
print("integer assignment",sorted(counts.items()))
for t,q in [(2,0),(2,1),(3,0),(3,2),(4,0),(4,2),(5,0),(5,3),(6,1)]:
    n=3*t-2+2*q
    N=(2*n*n+5*n+2-t)//(2*t)
    while N>=3*n and ((n+t)//2+n*N)%2!=1:N-=1
    if N<3*n:continue
    for seed in range(20261215,20261240):
        try:
            dims=projected(n,N,t,seed)
            break
        except AssertionError:continue
    else:raise AssertionError((n,N,t))
    print("projected tall extension",n,N,t,audit(n,t),seed,dims)
