import numpy as np
from base import rank,null,rref

def run(a,b,ns,m,r,p,seed):
    rng=np.random.default_rng(seed); k=len(ns); N=sum(ns)+m; ds=[(a-n)*(b-n)-(r-n) for n in ns]; D=sum(ds); e=max(ds)
    assert min(ds)>0 and all(D-d<=n for n,d in zip(ns,ds)) and b>=N+2*e and r>=N and a-max(ns)>=m and a-max(ns)>=2 and D<=m*(m-1)
    G=[list(range(sum(ns[:t]),sum(ns[:t+1]))) for t in range(k)]; S=list(range(sum(ns),N)); E=[(i,j) for j in range(m) for i in range(m) if i!=j][:D]
    while True:
        X=rng.integers(0,p,(N,a),dtype=np.int64);Y=np.eye(b,dtype=np.int64)[:N].copy()
        if all(rank(X[T+S],p)==len(T)+m for T in G):break
    AX=[null(X[T],p) for T in G];BY=[null(Y[T],p) for T in G]; ranges=[list(range(sum(ds[:t]),sum(ds[:t+1]))) for t in range(k)]; H=[None]*D
    for t,T in enumerate(G):
        C=AX[t];d=C.shape[1];xs=X[S]@C%p;_,piv=rref(xs,p);R,_=rref(np.hstack([xs[:,piv],np.eye(m,dtype=np.int64)]),p);inv=R[:,m:]
        # two common independent linear forms for private diagonal pivot column arrays.
        u=C[:,0];v=C[:,1]
        for l,fid in enumerate(ranges[t]):
            Ht=np.zeros((a,b),dtype=np.int64);i,j=E[fid];w=np.zeros(d,dtype=np.int64);w[piv]=inv[:,i];Ht[:,S[j]]=C@w%p
            Ht[:,N+l]=u;Ht[:,N+e+l]=v
            for other,Tv in enumerate(G):
                if other==t:continue
                other_ids=[i for i in range(D) if i not in ranges[other]];col=Tv[other_ids.index(fid)]
                L=null((X[col]@C%p).reshape(1,-1),p)
                while True:
                    f=C@L@rng.integers(0,p,L.shape[1],dtype=np.int64)%p
                    if np.any(f):break
                Ht[:,col]=f
            assert all(int(x@Ht@y%p)==0 for x,y in zip(X,Y))
            H[fid]=Ht
    vals=np.array([[X[S[i]]@h@Y[S[j]]%p for h in H] for i,j in E]);assert np.array_equal(vals,np.eye(D,dtype=np.int64))
    evals=[]
    for t,T in enumerate(G):
        A=np.array([np.outer(x@AX[t]%p,y@BY[t]%p).ravel() for i,(x,y) in enumerate(zip(X,Y)) if i not in T]);assert rank(A,p)==N-len(T);evals.append(A)
    attempts=0
    while len(X)<r:
        attempts+=1;assert attempts<10000
        x=rng.integers(0,p,a,dtype=np.int64);C=np.stack([x@h%p for h in H]);
        if rank(C,p)!=D:continue
        if any(rank(C[[i for i in range(D) if i not in ranges[t]]][:,G[t]],p)!=D-ds[t] for t in range(k)):continue
        if any(not x@AX[t][:,0]%p or not x@AX[t][:,1]%p for t in range(k)):continue
        K=null(C,p);y=K@rng.integers(0,p,K.shape[1],dtype=np.int64)%p
        new=[np.outer(x@ax%p,y@by%p).ravel() for ax,by in zip(AX,BY)]
        if any(rank(np.vstack([A,e]),p)!=len(A)+1 for A,e in zip(evals,new)):continue
        evals=[np.vstack([A,e]) for A,e in zip(evals,new)];X=np.vstack([X,x]);Y=np.vstack([Y,y])
    pair=np.array([np.outer(x,y).ravel() for x,y in zip(X,Y)]);assert rank(pair,p)==r
    W=[]
    for t,T in enumerate(G):
        A=np.vstack([pair]+[np.vstack([np.kron(np.eye(a,dtype=np.int64),Y[i].reshape(1,-1)),np.kron(X[i].reshape(1,-1),np.eye(b,dtype=np.int64))]) for i in T]);K=null(A,p);assert K.shape==(a*b,ds[t]);assert rank(np.column_stack([K]+[H[l].ravel() for l in ranges[t]]),p)==ds[t];W.append(K)
    P=np.array([np.outer(X[S[i]],Y[S[j]]).ravel() for i,j in E])@np.hstack(W)%p;assert rank(P,p)==D
    print('HIGHER',dict(a=a,b=b,n=ns,m=m,r=r,p=p,d=ds,rank=D,extra=r-N,attempts=attempts),flush=True)
if __name__=='__main__':
    for p in (1009,1013):
        for a,b,n,k,m,d in [(6,13,3,2,3,2),(6,15,3,2,3,3),(8,20,4,3,4,2),(9,23,5,3,4,2),(8,18,4,2,4,3),(9,27,5,3,4,2)]:
            r=(a-n)*(b-n)+n-d;run(a,b,[n]*k,m,r,p,20261203+a+b+p)
    print('ALL_HIGHER_ACCEPTED')
