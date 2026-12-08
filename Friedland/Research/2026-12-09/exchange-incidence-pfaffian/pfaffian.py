"""Pfaffian graph/contact-jet checks, with the actual common factors.
No universal graph nondefectivity is inferred from these tests.
"""
from math import comb
import numpy as np
from verify import params,rank,null


def pfaffian(M,p):
    M=M.copy()%p; n=len(M);d=1
    assert n%2==0 and not np.any((M+M.T)%p)
    for k in range(0,n,2):
        j=next((j for j in range(k+1,n) if M[k,j]),None)
        if j is None:return 0
        if j!=k+1:
            M[[j,k+1],:]=M[[k+1,j],:];M[:,[j,k+1]]=M[:,[k+1,j]];d=-d
        v=int(M[k,k+1]);d=d*v%p
        if k+2<n:
            a=M[k,k+2:].copy();b=M[k+1,k+2:].copy()
            M[k+2:,k+2:]=(M[k+2:,k+2:]+(np.outer(b,a)-np.outer(a,b))*pow(v,-1,p))%p
    return d%p

def pf_vector(M,p):
    m=len(M);idx=np.arange(m)
    v=np.array([(-1)**j*pfaffian(M[np.ix_(idx!=j,idx!=j)],p) for j in range(m)],np.int64)%p
    assert not np.any(M@v%p)
    return v

def weights(n,p):
    w=np.array([-sum(pow(j,-1,p) for j in range(1,n+1))]+[(-1)**(j+1)*comb(n,j)*pow(j,-1,p) for j in range(1,n+1)],np.int64)%p
    for k in range(n+1):assert sum(int(w[j])*j**k for j in range(n+1))%p==int(k==1)
    return w

def test(a,m,p):
    r,delta,sig=params(a,m);n=a+m
    rng=np.random.default_rng(2026120904+100*a+m)
    X=rng.integers(1,997,(r,a));W=rng.integers(1,997,(r,m));A=np.eye(a,dtype=np.int64);B=np.eye(m,dtype=np.int64)
    sj,sk=np.triu_indices(m);aj,ak=np.triu_indices(m,1)
    def prod(x,z):return np.outer(x,z).ravel()
    def wedge(u,v):return u[aj]*v[ak]-v[aj]*u[ak]
    S=np.array([col for x,w in zip(X,W) for col in ([prod(e,w[sj]*w[sk]) for e in A]+[prod(x,v[sj]*w[sk]+w[sj]*v[sk]) for v in B])]).T%p
    K=np.array([prod(x,wedge(v,w)) for x,w in zip(X,W) for v in B]).T%p
    N=null(S,p);Q=null(K.T,p);F=(Q@rng.integers(1,997,Q.shape[1])%p).reshape(a,-1)
    mats=np.zeros((a,m,m),np.int64);mats[:,aj,ak]=F;mats[:,ak,aj]=-F
    D=np.zeros((r*n,r*m),np.int64);contact=[];graph=[];sumlocal=regular=0
    weight=weights(m//2,p)
    for z,(x,w) in enumerate(zip(X,W)):
        Bz=np.einsum('ijk,k->ij',mats,w)%p;Az=np.einsum('i,ijk->kj',x,mats)%p
        T=np.vstack([Bz,Az]);D[z*n:(z+1)*n,z*m:(z+1)*m]=T
        sumlocal+=rank(T,p);L=null(T.T,p);Slocal=S[:,z*n:(z+1)*n];SL=Slocal@L%p
        contact.append(SL)
        Fx=np.einsum('i,ijk->jk',x,mats)%p;alpha=rank(Fx,p)
        if m%2:
            if alpha==m-1:
                regular+=1;P=pf_vector(Fx,p);w0=next(j for j in range(m) if w[j]%p)
                lam=int(P[w0])*pow(int(w[w0]%p),-1,p)%p
                assert lam and np.array_equal(P,lam*w%p)
                cols=[]
                for j in range(a):
                    derivative=sum(int(weight[t])*pf_vector(Fx+t*mats[j],p) for t in range(len(weight)))%p
                    dp=derivative*pow(lam,-1,p)%p
                    assert not np.any((Fx@dp+mats[j]@w)%p)
                    v=np.concatenate([A[j],dp]);assert not np.any(T.T@v%p)
                    cols.append(Slocal@v%p)
                G=np.array(cols).T;assert rank(G,p)==a and rank(np.column_stack([G,SL]),p)==a
                graph.append(G)
            else:
                assert not np.any(pf_vector(Fx,p));graph.append(SL)
        else:
            assert pfaffian(Fx,p)==0
            if alpha==m-2:
                V=null(Fx,p);assert V.shape[1]==2
                w2=next(V[:,j] for j in range(2) if rank(np.column_stack([w,V[:,j]]),p)==2)
                g=np.array([sum(int(weight[t])*pfaffian(Fx+t*mats[j],p) for t in range(len(weight)))%p for j in range(a)])
                h=np.einsum('j,ijk,k->i',w,mats,w2)%p
                assert bool(np.any(g))==bool(np.any(h))
                if np.any(h):
                    i=next(j for j in range(a) if h[j]);mu=int(g[i])*pow(int(h[i]),-1,p)%p
                    assert mu and np.array_equal(g,mu*h%p)
                    assert rank(T,p)==m-1 and rank(SL,p)==a
                    regular+=1
            graph.append(SL)
    contactrank=rank(np.column_stack(contact),p);graphrank=rank(np.column_stack(graph),p)
    rho=rank(N.T@D%p,p)
    assert graphrank==contactrank
    assert rho==sumlocal-S.shape[0]+contactrank
    if regular==r:assert rho==delta+sig-(a*r-contactrank)
    print('pfaffian/contact',a,m,p,'regular labels',regular,'/',r,'contact rank',contactrank,'/',a*r,'Phi rank',rho,'/',delta+sig,flush=True)

if __name__=='__main__':
    for a,m in [(9,9),(9,10),(11,12)]:
        for p in (1009,1013):test(a,m,p)
