import numpy as np
from base import rank,null,rref

def construct(a,b,ns,m,d,p,seed,mode):
    rng=np.random.default_rng(seed);k=len(ns);N=sum(ns)+m
    r=(a-ns[0])*(b-ns[0])+ns[0]-d
    ds=[(a-n)*(b-n)-(r-n) for n in ns];K=sum(ds)
    assert k>=2 and min(ds)>0 and r>=N and a-max(ns)>=m>=2 and K<=m*(m-1)
    G=[list(range(sum(ns[:t]),sum(ns[:t+1]))) for t in range(k)];S=list(range(sum(ns),N)); edges=[(i,j) for j in range(m) for i in range(m) if i!=j][:K]
    ids=[list(range(sum(ds[:t]),sum(ds[:t+1]))) for t in range(k)]
    H=[None]*K
    if mode=='reuse':
        assert b>=N and all(K-dt<=n for n,dt in zip(ns,ds))
        Y=np.eye(b,dtype=np.int64)[:N].copy()
        for _ in range(100):
            X=rng.integers(0,p,(N,a),dtype=np.int64)
            if all(rank(X[T+S],p)==len(T)+m for T in G):break
        else: raise AssertionError('initial X')
        AX=[null(X[T],p) for T in G];BY=[null(Y[T],p) for T in G]
        for t,T in enumerate(G):
            C=AX[t];q=C.shape[1]; xs=X[S]@C%p;_,pp=rref(xs,p);R,_=rref(np.hstack([xs[:,pp],np.eye(m,dtype=np.int64)]),p);inv=R[:,m:]
            used=[]; v=(t+1)%k
            for l,fid in enumerate(ids[t]):
                ht=np.zeros((a,b),dtype=np.int64);i,j=edges[fid];w=np.zeros(q,dtype=np.int64);w[pp]=inv[:,i];source=C@w%p;ht[:,S[j]]=source
                for v2,Tv in enumerate(G):
                    if v2==t:continue
                    other=[i for i in range(K) if i not in ids[v2]]; col=Tv[other.index(fid)];L=null((X[col]@C%p).reshape(1,-1),p)
                    for _ in range(200):
                        f=C@L@rng.integers(0,p,L.shape[1],dtype=np.int64)%p
                        if not np.any(f):continue
                        if v2==v and (rank(np.stack([source,f]),p)<2 or any(rank(np.stack([f,g]),p)<2 for g in used)):continue
                        break
                    else:raise AssertionError('pole choice')
                    ht[:,col]=f
                    if v2==v:used.append(f)
                H[fid]=ht
            assert len(used)==ds[t]
    else:
        assert a>=N+1 and b>=N+K+1 and all(K-dt<=2*n for n,dt in zip(ns,ds))
        X=np.eye(a,dtype=np.int64)[:N].copy();Y=np.eye(b,dtype=np.int64)[:N].copy()
        AX=[null(X[T],p) for T in G];BY=[null(Y[T],p) for T in G]
        xstar=N;ystar=N
        for t,T in enumerate(G):
            for l,fid in enumerate(ids[t]):
                ht=np.zeros((a,b),dtype=np.int64);i,j=edges[fid];ht[S[i],S[j]]=1
                ht[xstar,N+1+fid]=1;ht[S[0],N+1+fid]=fid+1
                for v,Tv in enumerate(G):
                    if v==t:continue
                    other=[i for i in range(K) if i not in ids[v]];pos=other.index(fid);n=len(Tv)
                    if pos<n:ht[xstar,Tv[pos]]=1
                    else:ht[Tv[pos-n],ystar]=1
                H[fid]=ht
        for t,T in enumerate(G):
            other=[i for i in range(K) if i not in ids[t]]
            lift=np.array([np.r_[H[j][T,ystar],H[j][xstar,T]] for j in other]);assert rank(lift,p)==K-ds[t]
        assert rank(np.array([h[xstar] for h in H]),p)==K
        assert all(h[xstar,ystar]==0 for h in H)
    assert all(all(int(x@ht@y%p)==0 for x,y in zip(X,Y)) for ht in H)
    assert np.array_equal(np.array([[X[S[i]]@h@Y[S[j]]%p for h in H] for i,j in edges]),np.eye(K,dtype=np.int64))
    # Verify ranks of original evaluations in each receiver quotient.
    evals=[]
    for t,T in enumerate(G):
        A=np.array([np.outer(x@AX[t]%p,y@BY[t]%p).ravel() for i,(x,y) in enumerate(zip(X,Y)) if i not in T]);assert rank(A,p)==N-len(T);evals.append(A)
    tries=0
    while len(X)<r:
        tries+=1;assert tries<10000
        x=rng.integers(0,p,a,dtype=np.int64);C=np.stack([x@h%p for h in H]);
        if rank(C,p)!=K:continue
        if mode=='reuse' and any(rank(C[[i for i in range(K) if i not in ids[t]]][:,G[t]],p)!=K-ds[t] for t in range(k)):continue
        Z=null(C,p);y=Z@rng.integers(0,p,Z.shape[1],dtype=np.int64)%p
        new=[np.outer(x@ax%p,y@by%p).ravel() for ax,by in zip(AX,BY)]
        if any(rank(np.vstack([A,e]),p)!=len(A)+1 for A,e in zip(evals,new)):continue
        evals=[np.vstack([A,e]) for A,e in zip(evals,new)];X=np.vstack([X,x]);Y=np.vstack([Y,y])
    pair=np.array([np.outer(x,y).ravel() for x,y in zip(X,Y)]);assert rank(pair,p)==r
    W=[]
    for t,T in enumerate(G):
        A=np.vstack([pair]+[np.vstack([np.kron(np.eye(a,dtype=np.int64),Y[i].reshape(1,-1)),np.kron(X[i].reshape(1,-1),np.eye(b,dtype=np.int64))]) for i in T]);W0=null(A,p);assert W0.shape==(a*b,ds[t]);assert rank(np.column_stack([W0]+[H[l].ravel() for l in ids[t]]),p)==ds[t];W.append(W0)
    P=np.array([np.outer(X[S[i]],Y[S[j]]).ravel() for i,j in edges])@np.hstack(W)%p;assert rank(P,p)==K
    print(mode,dict(a=a,b=b,ns=ns,m=m,r=r,p=p,ds=ds,rank=K,extra=r-N,attempts=tries,old_aux_condition=b>=N+2*max(ds)),flush=True)

if __name__=='__main__':
    # All reuse cases violate the old auxiliary-column condition.
    for p in (1009,1013):
        for a,b,n,k,m,d in [(5,8,2,2,3,2),(6,9,3,2,3,3),(7,12,4,2,3,3),(6,12,3,3,3,1),(8,16,4,3,4,2),(9,19,5,3,4,2),(4,6,2,2,2,1)]:
            construct(a,b,[n]*k,m,d,p,20261203+a+b+p,'reuse')
        # These all violate the old K-d<=n restriction; both-axis lifting reaches 2n.
        for a,b,n,k,m,d in [(6,10,1,2,3,2),(7,10,1,3,3,1),(9,15,2,2,4,3),(9,17,2,2,4,4),(10,16,2,3,3,2)]:
            construct(a,b,[n]*k,m,d,p,20261203+a+b+p,'two-axis')
    print('ALL_ACCEPTED',flush=True)
