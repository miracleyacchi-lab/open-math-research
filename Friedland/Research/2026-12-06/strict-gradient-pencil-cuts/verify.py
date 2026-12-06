"""Exact finite-field witnesses for strict gradient-plane cuts in the actual grouped pencil family."""
from collections import Counter
import numpy as np


def null(A,p):
    A=np.array(A,dtype=np.int64).copy()%p
    m,n=A.shape;k=0;P=[]
    for j in range(n):
        if k==m:break
        ids=np.flatnonzero(A[k:,j])
        if not len(ids):continue
        i=k+int(ids[0]);A[[i,k]]=A[[k,i]]
        A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
        col=A[:,j].copy();col[k]=0
        A=(A-col[:,None]*A[k])%p
        P.append(j);k+=1
    F=[j for j in range(n) if j not in P]
    Z=np.zeros((len(F),n),np.int64);Z[np.arange(len(F)),F]=1
    if P:Z[:,P]=-A[:k,F].T%p
    return Z


def rank(A,p):
    return A.shape[1]-len(null(A,p))


def pencils(B,C,p):
    q,n,U=B.shape;V=C.shape[-1];out=[]
    for h in range(n):
        i=(h-1)%n
        cols=[np.outer(B[j,k]-B[j,h],C[j,k]-C[j,h]).ravel() for j in range(q) for k in range(n) if k!=h]
        cols += [np.outer(B[k,i]-B[k,h],C[j,i]-C[j,h]).ravel() for j in range(q) for k in range(q) if j!=k]
        L=null(cols,p).reshape(-1,U,V)
        if len(L)!=2:return None
        PB=np.hstack((-B[:,h].T,np.eye(U,dtype=np.int64)))
        PC=np.hstack((-C[:,h].T,np.eye(V,dtype=np.int64)))
        out.append(PB.T@L@PC%p)
    return np.array(out)


def gradients(B,C,L,j,i,p):
    q,n,U=B.shape;V=C.shape[-1];u=q+U;v=q+V
    x=np.r_[np.eye(q,dtype=np.int64)[j],B[j,i]]
    y=np.r_[np.eye(q,dtype=np.int64)[j],C[j,i]]
    assert not np.any(np.einsum('i,hkij,j->hk',x,L,y)%p)
    fx=np.arange(u)!=j;fy=np.arange(v)!=j
    left=(L@y)[:,:,fx];right=(x@L)[:,:,fy]
    g=np.concatenate((left,right),axis=2)%p
    assert not np.any(g[i])
    Q=L[i][:,fx,:][:,:,fy]
    return np.delete(g,i,axis=0),Q


def cut_certificate(g,p,rng):
    m,_,S=g.shape
    # Each row a representative; its mate completes its pair.
    c=rng.integers(0,p,m,dtype=np.int64)
    G=(g[:,0]+c[:,None]*g[:,1])%p
    K=null(G,p)
    if len(K)!=S-m:return False,False,False
    P=g[:,1]@K.T%p
    if np.any(np.all(P==0,axis=1)):return True,False,False
    points=set()
    for a in P:
        k=int(np.flatnonzero(a)[0]);a=a*pow(int(a[k]),-1,p)%p
        points.add(tuple(a.tolist()))
    return True,True,len(points)==m


def direct_rank(g,p,rng):
    m,_,S=g.shape
    v=rng.integers(0,p,S,dtype=np.int64)
    s=g@v%p
    if np.any(np.all(s==0,axis=1)):return False
    G=(s[:,1,None]*g[:,0]-s[:,0,None]*g[:,1])%p
    return rank(G,p)==m


def formats():
    for q in range(2,5):
        for u in range(2*q+1,4*q):
            for v in range(u,45):
                if (u*v-2)%q:continue
                n=(u*v-2)//q-u-v+2
                S=u+v-2;r=n*q+1
                if not(v<=n<=min(27,(u-1)*(v-1),S-1)):continue
                if (n*u*v+n+S-1)//(n+S)!=r:continue
                yield q,u,v,n


def main():
    cfg=list(formats())
    # stratify by q, and include the smallest slack=1 case.
    rng=np.random.default_rng(2026120615)
    cases=[]
    for q in sorted({x[0] for x in cfg}):
        pool=[x for x in cfg if x[0]==q]
        cases += [pool[i] for i in rng.choice(len(pool),min(2,len(pool)),replace=False)]
    if (2,5,12,14) not in cases:cases.append((2,5,12,14))
    print('suite',len(cases),cases,flush=True)
    for p in [1009,1013]:
        count=Counter()
        for q,u,v,n in cases:
            count['formats']+=1
            B=rng.integers(0,p,(q,n,u-q),dtype=np.int64);C=rng.integers(0,p,(q,n,v-q),dtype=np.int64)
            L=pencils(B,C,p)
            if L is None:
                count['pencil_rank_fail']+=1;continue
            for j,i in [(0,0),(q-1,n//2)]:
                count['base_points']+=1
                g,Q=gradients(B,C,L,j,i,p)
                count['own_rank_ge3']+=max(rank(Q[0],p),rank(Q[1],p))>=3
                a,b,c=cut_certificate(g,p,rng)
                count['rep_rank_full']+=a;count['weak_cuts_certified']+=b;count['strict_cuts_certified']+=c
                if c:
                    assert b and a
                    count['strict_and_own_rank_ge3']+=max(rank(Q[0],p),rank(Q[1],p))>=3
                count['direction_rank_full']+=direct_rank(g,p,rng)
                if not c:print('not certified',p,(q,u,v,n),j,i,a,b,c,flush=True)
        print('GF',p,dict(count),flush=True)

if __name__=='__main__':main()
