"""Supplementary finite checks: arithmetic and the projected RS code only."""
import numpy as np
from math import ceil
P=1009
def parts(n,N,mu):
    if mu==1:
        return [(2,3,1,1),(n-2,n-2,0,0)]
    d=[n//mu+(i<n%mu) for i in range(mu)]
    l=[2-(v*(n-N)+1)%2 for v in d]
    l[0]+=2
    assert sum(l)<=n+1 and (n+1-sum(l))%2==0
    l[0]+=n+1-sum(l)
    return [(v,w,1,int(i==0)) for i,(v,w) in enumerate(zip(d,l))]
count=0
for n in range(3,70):
    for N in [3*n,3*n+1,4*n+3,(n+2)**2-1,n**3+2]:
        for mu in range(1,n//2+1):
            if (mu+n*N)%2!=1:continue
            out=parts(n,N,mu)
            assert sum(x[0] for x in out)==n and sum(x[1] for x in out)==n+1
            for d,w,s,e in out:
                m=d*N+w
                C=(m+n*d+s)//2
                assert 2*C==m+n*d+s and m-e>=C
                if s:
                    B=n*d+s-w+e
                    assert d<=n-1 and C-e>=2*n*d and B>=0
                    assert C-e-B>=N-n+1 and C-e-B-n*d>=1
            count+=1
print("allocation checks",count)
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
def replay(n,N,mu,seed):
    rng=np.random.default_rng(seed)
    a=n+2
    xp=rng.integers(0,P,a)
    short=rng.integers(0,P,(N,n,a))
    tall=rng.integers(0,P,(n,a))
    tall=np.vstack([xp,tall])
    sb=tb=0
    ranks=[]
    for d,w,s,e in parts(n,N,mu):
        m=d*N+w
        C=(m+n*d+s)//2
        X=np.vstack([short[:,sb:sb+d].reshape(-1,a),tall[tb:tb+w]])
        sb+=d;tb+=w
        nodes=np.arange(1,m+1,dtype=np.int64)
        V=np.ones((m,C),dtype=np.int64)
        for k in range(1,C):V[:,k]=V[:,k-1]*nodes%P
        def projection(owner,zero,dim):
            A=kernel(owner)
            assert A.shape==(a,2)
            Q=X@A%P
            Z=V[zero]
            O=np.zeros_like(Z)
            M=np.vstack([np.hstack([V*Q[:,0,None],V*Q[:,1,None]]),np.hstack([Z,O]),np.hstack([O,Z])])
            K=kernel(M)
            assert K.shape[1]==dim
            coef=xp@A%P
            return (coef[0]*K[:C]+coef[1]*K[C:])%P
        W=[projection(tall[1:],list(range(N*d+e,m)),max(0,n*d+s-w+e))]
        for j in range(n-1,N):
            zero=[((j-t)%N)*d+h for t in range(n) for h in range(d)]
            W.append(projection(short[j],zero,s))
        W=np.hstack(W)
        assert kernel(W).shape[1]==0
        ranks.append(W.shape[1])
    return ranks
for n,N,mu in [(3,10,1),(4,12,1),(5,15,2),(6,18,3),(7,22,3),(8,24,3),(10,30,5)]:
    assert (mu+n*N)%2==1
    for seed in range(20261215,20261315):
        try:
            rank=replay(n,N,mu,seed)
            break
        except AssertionError:
            continue
    else:raise AssertionError((n,N,mu))
    print("reduced RS injective",n,N,mu,seed,rank)
