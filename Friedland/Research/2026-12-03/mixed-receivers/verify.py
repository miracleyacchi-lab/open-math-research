import numpy as np
from itertools import product
from base import rank,null,matrix_data,direct, reduced

def construct(a,b,n,k,m,p,seed):
    rng=np.random.default_rng(seed); r=(a-n)*(b-n)+n-1; N=k*n+m
    assert b>=N and r>=N and a-n>=max(3,m) and 2<=k<=n+1 and k<=m*(m-1)
    edges=[(i,j) for j in range(m) for i in range(m) if i!=j][:k]
    G=[list(range(t*n,(t+1)*n)) for t in range(k)]; S=list(range(k*n,N))
    # Generic x; independent y for all initially marked pairs.
    while True:
        X=rng.integers(0,p,(N,a),dtype=np.int64);Y=np.eye(b,dtype=np.int64)[:N].copy()
        if all(rank(X[T+S],p)==n+m for T in G):break
    H=[]
    for t,T in enumerate(G):
        C=null(X[T],p);d=C.shape[1];xs=X[S]@C%p
        # Source columns: prescribed complete m by m grid (only selected edge t nonzero).
        _, piv=__import__('base').rref(xs,p)
        assert len(piv)==m
        aug=np.hstack([xs[:,piv],np.eye(m,dtype=np.int64)])
        R,_=__import__('base').rref(aug,p);inv=R[:,m:]
        Ht=np.zeros((a,b),dtype=np.int64)
        i,j=edges[t];w=np.zeros(d,dtype=np.int64);w[piv]=inv[:,i];Ht[:,S[j]]=C@w%p
        # For each target v, distinct columns are reserved for the other forms u.
        for v,Tv in enumerate(G):
            if v==t:continue
            pos=[u for u in range(k) if u!=v].index(t); col=Tv[pos]
            L=null((X[col]@C%p).reshape(1,-1),p)
            for _ in range(100):
                f=C@L@rng.integers(0,p,L.shape[1],dtype=np.int64)%p
                if rank(np.column_stack([Ht[:,S[j]],f]),p)==2:break
            else:raise AssertionError('bad column')
            Ht[:,col]=f
        assert rank(Ht,p)>=2
        assert all(int(x@Ht@y%p)==0 for x,y in zip(X,Y))
        H.append(Ht)
    # Add common zeros, each giving an independent diagonal in every target quotient.
    # Compute their images by quotient matrices; span is full H_t^perp after r-n points.
    AX=[null(X[T],p) for T in G]; BY=[null(Y[T],p) for T in G]
    evals=[]
    for t,T in enumerate(G):
        E=np.array([np.outer(x@AX[t]%p,y@BY[t]%p).ravel() for i,(x,y) in enumerate(zip(X,Y)) if i not in T])
        assert rank(E,p)==N-n;evals.append(E)
    attempts=0
    while len(X)<r:
        attempts+=1;assert attempts<10000
        x=rng.integers(0,p,a,dtype=np.int64);C=np.stack([x@h%p for h in H]);
        if rank(C,p)!=k:continue
        if any(rank(C[np.arange(k)!=t][:,G[t]],p)!=k-1 for t in range(k)):continue
        Yker=null(C,p);y=Yker@rng.integers(0,p,Yker.shape[1],dtype=np.int64)%p
        new=[np.outer(x@ax%p,y@by%p).ravel() for ax,by in zip(AX,BY)]
        if any(rank(np.vstack([E,e]),p)!=len(E)+1 for E,e in zip(evals,new)):continue
        evals=[np.vstack([E,e]) for E,e in zip(evals,new)]
        X=np.vstack([X,x]);Y=np.vstack([Y,y])
    # Independently construct actual annihilators, without using H.
    pair=np.array([np.outer(x,y).ravel() for x,y in zip(X,Y)]);assert rank(pair,p)==r
    W=[]
    for t,T in enumerate(G):
        arr=np.vstack([pair]+[np.vstack([np.kron(np.eye(a,dtype=np.int64),Y[i].reshape(1,-1)),np.kron(X[i].reshape(1,-1),np.eye(b,dtype=np.int64))]) for i in T])
        K=null(arr,p);assert K.shape==(a*b,1);assert rank(np.column_stack([K,H[t].ravel()]),p)==1;W.append(K)
    A=np.vstack([np.outer(X[S[i]],Y[S[j]]).ravel() for i,j in edges])@np.hstack(W)%p
    assert rank(A,p)==k
    print('INCIDENCE',dict(a=a,b=b,n=n,k=k,m=m,r=r,p=p,rank=rank(A,p),extra=r-N,attempts=attempts),flush=True)

def test_partition(p,seed,count):
    rng=np.random.default_rng(seed)
    for z in range(count):
        n=int(rng.integers(1,7));g=int(rng.integers(1,4)); mats=[rng.integers(0,4,(int(rng.integers(1,4)),n),dtype=np.int64) for _ in range(g)]
        # Include dependent and absent columns.
        for M in mats:M[:,rng.random(n)<.25]=0
        ranks=[{mask:rank(M[:,[i for i in range(n) if (mask>>i)&1]],p) for mask in range(1<<n)} for M in mats]
        best=max((sum(x>=0 for x in assignment) for assignment in product(range(-1,g),repeat=n) if all(ranks[j][sum(1<<i for i,x in enumerate(assignment) if x==j)]==sum(x==j for x in assignment) for j in range(g))),default=0)
        obs=max(rank(np.vstack([M*rng.integers(0,p,(1,n),dtype=np.int64)%p for M in mats]),p) for _ in range(5));assert obs==best
    print('PARTITION',p,count,flush=True)

def perfect(a,b,p,seed,do_direct):
    r=(a-2)*(b-2)+1;s=a+b-2;assert s%2==1 and r%(2*s-1)==0
    l=r//(2*s-1);c=l*s;doubles=l*(s-1);assert r==2*doubles+l and a*b*c==r*(s+c)
    rng=np.random.default_rng(seed);ids=[np.array([2*i,2*i+1]) for i in range(doubles)]+[np.array([2*doubles+i]) for i in range(l)]
    # First half source doubles each provide 2 rows for a singleton; rest pair double receivers.
    half=doubles//2;k=(s-1)//2; targets=[(doubles+i//k,) for i in range(half)]
    # Assign distinct pairs avoiding self; simple cyclic rotate until true.
    pairs=[(2*i,2*i+1) for i in range(half)]
    for shift in range(half):
        chosen=[pairs[(i+shift)%half] for i in range(half)]
        if all(half+i not in t for i,t in enumerate(chosen)):break
    else:raise AssertionError('no derangement')
    targets+=chosen
    from base import rref
    for trial in range(10):
        data=matrix_data(a,b,r,p,rng)
        if data is None:continue
        X,Y,V,U=data;W=[null(np.vstack([U[i] for i in I]),p) for I in ids]
        if [w.shape[1] for w in W]!=[1]*doubles+[s-1]*l:continue
        L=[null(np.vstack([U[i] for i in I]).T,p).T for I in ids]; Z0=np.eye(c,dtype=np.int64)[np.repeat(np.arange(c),[2]*doubles+[1]*l)];Z1=np.zeros_like(Z0)
        for g,t in enumerate(targets):Z1[ids[g][0],list(t)]=1
        offsets=np.cumsum([0]+[w.shape[1] for w in W]);A=np.zeros((2*doubles,offsets[-1]),dtype=np.int64)
        for g,t in enumerate(targets):
            for h in t:A[2*g:2*g+2,offsets[h]:offsets[h+1]]=L[g][:,:s]@U[ids[g][0]]@W[h]%p
        if rank(A,p)==len(A):break
    else:raise AssertionError('first rank')
    literal=None
    if do_direct:
        literal=max(direct(X,Y,(Z0+e*Z1)%p,p) for e in (1,2,3));assert literal==a*b*c
    print('PERFECT',dict(a=a,b=b,c=c,r=r,p=p,l=l,rank=len(A),literal=literal),flush=True)

if __name__=='__main__':
    for p in (1009,1013):
        for n,k,m,a,b in [(2,2,2,5,6),(2,2,2,5,10),(2,3,3,5,9),(3,4,3,6,15),(4,5,3,7,23),(3,2,2,7,8)]:construct(a,b,n,k,m,p,20261203+p+n*k+b)
        test_partition(p,231+p,30)
        for a,b in [(5,10),(6,7),(7,27),(9,52)]:
            s=a+b-2;r=(a-2)*(b-2)+1
            if s%2==1 and r%(2*s-1)==0:perfect(a,b,p,7321+p+a,a*b*(r*s//(2*s-1))<=700)
    print('ALL_ACCEPTED')
