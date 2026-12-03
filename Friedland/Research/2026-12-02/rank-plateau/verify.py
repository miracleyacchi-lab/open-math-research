"""Finite-field regressions for the generic rank-plateau decomposition.
Generic assertions proved separately in THEOREM.md. No random failure is a
certificate of characteristic-zero defectivity.
"""
import numpy as np
from itertools import chain


def rr(A,p):
    A=np.asarray(A,dtype=np.int64).copy()%p
    m,n=A.shape; k=0; piv=[]
    for j in range(n):
        nz=np.flatnonzero(A[k:,j])
        if not len(nz): continue
        i=k+int(nz[0]); A[[k,i]]=A[[i,k]]
        A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
        v=A[:,j].copy(); v[k]=0
        ix=np.flatnonzero(v)
        A[ix]=(A[ix]-v[ix,None]*A[k])%p
        piv.append(j); k+=1
        if k==m: break
    return A,piv


def rank(A,p): return len(rr(A,p)[1])


def null(A,p):
    R,P=rr(A,p); n=A.shape[1]; F=[i for i in range(n) if i not in set(P)]
    K=np.zeros((n,len(F)),dtype=np.int64)
    if F:
        K[F,range(len(F))]=1
        if P: K[P]=-R[:len(P),F]%p
    return K


def colbasis(A,p): return A[:,rr(A,p)[1]]%p


def rowbasis(A,p):
    R,P=rr(A,p); return R[:len(P)]


def same(A,B,p):
    return rank(A,p)==rank(B,p)==rank(np.hstack([A,B]),p)


def jac(U,Z,p):
    d=U[0].shape[1]; n=Z.shape[1]
    return np.concatenate([np.einsum('k,ij->ikj',z,u).reshape(len(u),n*d) for z,u in zip(Z,U)])%p


def rank_curve(U,Z,p): return [0]+[rank(jac(U,Z[:,:j],p),p) for j in range(1,Z.shape[1]+1)]


def split_check(U,Z,p,n,Wref=None):
    d=U[0].shape[1]; r=len(U)
    S=jac(U,Z[:,:n-1],p)
    # W = intersection of kernels of all A(e_i) modulo S.
    L=null(S.T,p)
    offsets=np.cumsum([0]+[len(u) for u in U])
    W=null(np.concatenate([L[offsets[i]:offsets[i+1]].T@u%p for i,u in enumerate(U)]),p)
    m=W.shape[1]; q=d-m
    if Wref is not None: assert same(W,Wref,p)
    UW=[u@W%p for u in U]
    tau=sum(rank(u,p) for u in UW)
    # Keep the image subsystem (possible redundant rows are harmless).
    assert rank(jac(UW,Z[:,:n-1],p),p)==tau
    # Complement to W; quotient out U_i(W) in each row block.
    C=np.hstack([W,np.eye(d,dtype=np.int64)])
    comp=C[:,rr(C,p)[1][m:]]
    Q=[null(uw.T,p).T@u@comp%p for u,uw in zip(U,UW)]
    assert rank(jac(Q,Z[:,:n+1],p),p)==(n+1)*q
    # Verify the actual projection of both kernels onto every coordinate.
    for j in [n,n+1]:
        K=null(jac(U,Z[:,:j],p),p)
        for l in range(j): assert same(K[l*d:(l+1)*d],W,p)
    f=rank_curve(U,Z,p);g=rank_curve(UW,Z,p);h=rank_curve(Q,Z,p)
    assert all(x==y+z for x,y,z in zip(f,g,h))
    assert f[n]-f[n-1]==f[n+1]-f[n]==q
    assert f[n]==n*q+tau
    return m,tau,len(f)-1


def random_invertible(d,rng,p):
    while True:
        G=rng.integers(0,p,(d,d),dtype=np.int64)
        if rank(G,p)==d:return G


def diag_cases(p):
    rng=np.random.default_rng(89231+p); total=0; widths=0
    counts_sets=[[1,2,5,5],[2,2,6,7,8],[1,4,7,7,9],[0,2,2,5,8,9],[1,1,1,8,8,8],[2,4,6,8,10,12]]
    for counts in counts_sets:
        d=len(counts);r=max(counts)+1; G=random_invertible(d,rng,p)
        U=[np.empty((0,d),dtype=np.int64) for _ in range(r)]
        for j,t in enumerate(counts):
            for i in rng.choice(r,t,replace=False): U[i]=np.vstack([U[i],G[j]])
        exact=[sum(min(t,n) for t in counts) for n in range(r+2)]
        for trial in range(3):
            Z=rng.integers(0,p,(r,r+1),dtype=np.int64);f=rank_curve(U,Z,p)
            assert f==exact
            for n in range(1,r+1):
                if exact[n]-exact[n-1]!=exact[n+1]-exact[n]:continue
                # Canonical W: coordinate directions whose node support is exhausted at n-1.
                active=[j for j,t in enumerate(counts) if t>n-1]
                Wref=null(G[active],p)
                if not 0<Wref.shape[1]<d: continue
                m,tau,N=split_check(U,Z,p,n,Wref);total+=1;widths+=N
        print('DIAGONAL',p,counts,'curve',exact,flush=True)
    return total,widths


def extension_cases(p):
    rng=np.random.default_rng(3198+p);total=widths=0
    # Triangular, genuinely coupled block row maps. W rank <=2 at each node;
    # few W rows in total and many quotient rows. W and quotient have distinct
    # saturation scales. We verify, not assume, the two rank conditions.
    for m,q,r,j in [(2,3,8,3),(3,3,9,4),(2,4,10,3),(3,4,12,4)]:
        d=m+q; G=random_invertible(d,rng,p); Wref=null(G[m:],p)
        for trial in range(3):
            U=[]
            for i in range(r):
                k=1 if i<m*(j-1) else 0
                Wrow=rng.integers(0,p,(k,m),dtype=np.int64)
                cross=rng.integers(0,p,(k,q),dtype=np.int64)
                Qrow=rng.integers(0,p,(min(2,q),q),dtype=np.int64)
                u=np.vstack([np.hstack([Wrow,cross]),np.hstack([np.zeros((len(Qrow),m),dtype=np.int64),Qrow])])@G%p
                U.append(rowbasis(u,p))
            Z=rng.integers(0,p,(r,r+1),dtype=np.int64)
            f=rank_curve(U,Z,p)
            assert f[j]-f[j-1]==f[j+1]-f[j]==q,(m,q,r,j,f)
            mm,tau,N=split_check(U,Z,p,j,Wref);total+=1;widths+=N
            print('EXTENSION',p,'m,q,r,j',m,q,r,j,'tau',tau,'curve',f,flush=True)
    return total,widths


def segre(a,b,r,p):
    rng=np.random.default_rng(10873+a*100+b*10+r+p)
    X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
    V=null(np.einsum('ri,rj->rij',X,Y).reshape(r,a*b),p); d=a*b-r
    assert V.shape[1]==d
    A=np.eye(a,dtype=np.int64);B=np.eye(b,dtype=np.int64)
    U=[]
    for x,y in zip(X,Y):
        rows=np.vstack([np.einsum('i,lj->lij',x,B).reshape(b,a*b),np.einsum('li,j->lij',A,y).reshape(a,a*b)])@V%p
        u=rowbasis(rows,p);assert len(u)==a+b-2
        U.append(u)
    Z=rng.integers(0,p,(r,r+1),dtype=np.int64);f=rank_curve(U,Z,p);slopes=np.diff(f)
    assert all(slopes[i]>=slopes[i+1] for i in range(len(slopes)-1))
    # For these small samples we test the direct curve, not genericity of failures.
    for j in range(1,r+1):
        if slopes[j-1]==slopes[j] and 0<slopes[j]<d:split_check(U,Z,p,j)
    print('SEGRE',p,(a,b,r),'d',d,'rs',r*(a+b-2),'curve',f,'increments',slopes.tolist(),flush=True)
    return len(f)-1

if __name__=='__main__':
    tot=wid=seg=0
    for p in (1009,1013):
        for fn in (diag_cases,extension_cases):
            t,w=fn(p);tot+=t;wid+=w
        for a,b,r in [(3,3,4),(3,5,7),(3,7,10),(4,4,7),(4,5,9),(5,8,18),(6,7,20),(7,8,24)]:seg+=segre(a,b,r,p)
    print('SUMMARY','nontrivial_plateau_cuts',tot,'all_width_rank_decompositions',wid,'actual_Segre_width_samples',seg,flush=True)
