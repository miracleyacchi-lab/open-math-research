import numpy as np
from math import gcd
P=1009
# Safe blocked Gauss: each BLAS dot sums nonnegative integer terms and the
# certified bound n*(p-1)^2 < 2**53 makes every double product/sum exact.
# All modular reductions are on int64, never floating remainders.
def kernel(A, bs=24):
    A=np.ascontiguousarray(np.asarray(A,dtype=np.int64)%P,dtype=np.float64)
    nr,nc=A.shape
    assert max(nr,nc)*(P-1)**2 < 2**53
    rank=0; piv=[]
    for lo in range(0,nc,bs):
        if rank==nr: break
        hi=min(nc,lo+bs); r0=rank
        M=np.zeros((nr-r0,hi-lo),dtype=np.float64)
        for j in range(lo,hi):
            I=np.flatnonzero(A[rank:,j])
            if not len(I): continue
            i=int(I[0]+rank); k=rank-r0
            if i!=rank:
                A[[i,rank]]=A[[rank,i]]
                M[[i-r0,k]]=M[[k,i-r0]]
            v=pow(int(A[rank,j]),-1,P)
            if hi<nc:
                row=A[rank,hi:].astype(np.int64)
                if k: row-=(M[k,:k]@A[r0:rank,hi:]).astype(np.int64)
                A[rank,hi:]=((row%P)*v)%P
            A[rank,j:hi]=(A[rank,j:hi].astype(np.int64)*v)%P
            if rank+1<nr:
                inp=A[rank+1:,j].copy()
                M[k+1:,k]=inp
                A[rank+1:,j:hi]=(A[rank+1:,j:hi]-inp[:,None]*A[rank,j:hi]).astype(np.int64)%P
            piv.append(j); rank+=1
            if rank==nr: break
        k=rank-r0
        if k and rank<nr and hi<nc:
            A[rank:,hi:]=(A[rank:,hi:]-M[k:,:k]@A[r0:rank,hi:]).astype(np.int64)%P
    free=[j for j in range(nc) if j not in set(piv)]
    X=np.zeros((nc,len(free)),dtype=np.float64)
    X[free]=np.eye(len(free))
    if free:
        for i in range(rank-1,-1,-1):
            p=piv[i]
            X[p]=(-(A[i,p+1:]@X[p+1:]).astype(np.int64))%P
    return X.astype(np.int64)


def verify(a,b,c,seed):
    n=(a-1)//2; s=n+1
    L=a+b-2; r=(a*b*c+L+c-1)//(L+c); E=a*b-r; Y=E-n*L
    assert a==2*n+1 and 4<=a<=b<c<(a-1)*(b-1)
    assert L==3*Y-1 and Y>=max(4*n,n*(n+1))
    K=r-n*c; j=c-2*K; ell=K-j; P0=c-K
    assert K>j>0 and P0==2*j+ell and ell*(Y-1)>=j
    pred=[i^1 for i in range(2*j)]
    if ell>=2:
        pred.extend(2*j+(i-1)%ell for i in range(ell))
    else:
        pred.extend([1]); pred[0]=2*j; pred[1]=0
    assert len(pred)==len(set(pred))==P0 and all(i!=k for i,k in enumerate(pred))
    rng=np.random.default_rng(seed)
    x=rng.integers(0,P,(r,a)); y=rng.integers(0,P,(r,b))
    radial=np.einsum("ri,rj->rij",x,y).reshape(r,a*b)%P
    W=kernel(radial)
    assert W.shape==(a*b,E)
    W=W.reshape(a,b,E)
    xjet=np.einsum("ri,ije->rje",x,W)%P
    yjet=np.einsum("rj,ije->rie",y,W)%P
    jet=[]
    for i in range(r):
        xx=list(range(a)); xx.remove(int(np.flatnonzero(x[i])[0]))
        yy=list(range(b)); yy.remove(int(np.flatnonzero(y[i])[0]))
        jet.append(np.vstack([xjet[i,yy],yjet[i,xx]]))
    jet=np.array(jet)
    coeff=[]
    for i,k in enumerate(pred):
        crosses=[y[n*k+q]@xjet[n*k+p]%P for p in range(n) for q in range(n) if p!=q]
        J=np.vstack([jet[n*i:n*i+n].reshape(-1,E),np.array(crosses)])
        V=kernel(J); assert V.shape==(E,Y)
        coeff.append(V)
    def out(H,base,i):
        w=rng.integers(0,P,s)
        X=np.vstack([w[p]*(jet[base+p]@coeff[i])%P for p in range(s)])
        return H@X%P
    highs=[]; lows=[]
    for k in range(K):
        base=n*P0+s*k
        G=jet[base:base+s].reshape(-1,E)
        assert kernel(G).shape[1]==0
        H=kernel(G.T).T; assert H.shape==(L-Y,s*L)
        if k<j:
            Q=kernel(np.column_stack([out(H,base,2*k),out(H,base,2*k+1)]))
            assert Q.shape==(2*Y,1) and np.any(Q[Y:])
            highs.append(Q[Y:])
        else:
            A=out(H,base,2*j+(k-j)); assert kernel(A).shape[1]==0
            Q=kernel(A.T).T
            assert Q.shape==(Y-1,L-Y)
            lows.append((Q@H%P,base))
    rows=[[] for _ in lows]
    for k,C in enumerate(highs):
        z=k%ell; H,base=lows[z]
        rows[z].append((out(H,base,2*k+1)@C%P).reshape(-1))
    counts=[]
    for X in rows:
        counts.append(len(X))
        if X: assert kernel(np.vstack(X).T).shape[1]==0
    assert sum(counts)==j
    return r,E,Y,K,j,ell,counts
# Both predecessor topologies including one singleton at sigma=0.
for a,b,c in [(7,63,64),(7,72,74),(7,102,107),(9,109,110),(11,164,165)]:
    R=verify(a,b,c,20261215)
    print("exact u2 delta1 literal rank",a*b*c,(a,b,c),R,flush=True)
