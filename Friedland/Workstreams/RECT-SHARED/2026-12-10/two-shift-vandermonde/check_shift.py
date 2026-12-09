"""Exact checks of two-shift normal jets; no rank-dependent retries."""
import numpy as np
from numba import njit
from shift import shift_gate

@njit
def rref(M,p):
    A=M.copy()%p;m,n=A.shape;k=0;piv=np.empty(min(m,n),np.int64)
    for j in range(n):
        i=k
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        for l in range(n):A[k,l],A[i,l]=A[i,l],A[k,l]
        v=A[k,j];iv=1;e=p-2
        while e:
            if e%2:iv=iv*v%p
            v=v*v%p;e//=2
        for l in range(j,n):A[k,l]=A[k,l]*iv%p
        for i in range(m):
            if i!=k:
                v=A[i,j]
                if v:
                    for l in range(j,n):A[i,l]=(A[i,l]-v*A[k,l])%p
        piv[k]=j;k+=1
        if k==m:break
    return A,piv[:k]

def rank(M,p):return len(rref(M,p)[1])
def inv(M,p):
    n=len(M);E,_=rref(np.concatenate([M,np.eye(n,dtype=np.int64)],axis=1),p)
    assert np.array_equal(E[:,:n],np.eye(n,dtype=np.int64));R=E[:,n:]
    assert np.array_equal(M@R%p,np.eye(n,dtype=np.int64));return R

def null(M,p):
    E,P=rref(M,p);n=M.shape[1];J=np.array([j for j in range(n) if j not in P],dtype=np.int64)
    N=np.zeros((n,len(J)),np.int64);N[J,np.arange(len(J))]=1;N[P,:]=-E[:len(P),J]%p
    assert not np.any(M@N%p);return N

def balanced(n,k):
    q,t=divmod(n,k);return [q+1]*t+[q]*(k-t)

def factors(b,c,p):
    r=(3*b*c+b+c)//(b+c+1);pl=r-b;q=r-c;u=2*b-r;v=2*c-r;k=pl-u;l=v-q
    assert shift_gate(b,c,r)[0]
    S=balanced(u,k);T=balanced(q,l)
    M=np.array([[max(0,s-t) for t in T] for s in S],dtype=np.int64)
    rem1=np.array([3*s+2 for s in S])-M.sum(axis=1)
    rem2=np.array([3*t+1 for t in T])-M.sum(axis=0)
    assert min(rem1)>=0 and min(rem2)>=0 and sum(rem1)==sum(rem2)
    for i in range(k):
        for j in range(l):
            d=min(rem1[i],rem2[j]);M[i,j]+=d;rem1[i]-=d;rem2[j]-=d
    assert not np.any(rem1) and not np.any(rem2)
    I=[[] for _ in S];J=[[] for _ in T];off=0
    for i in range(k):
        for j in range(l):
            ids=list(range(off,off+M[i,j]));I[i].extend(ids);J[j].extend(ids);off+=M[i,j]
    assert off==r
    x=np.arange(1,r+1,dtype=np.int64);assert r<p and p%3==2
    A=np.zeros((r,u),np.int64);P=np.zeros((pl,r),np.int64)
    B=np.zeros((r,v),np.int64);Q=np.zeros((q,r),np.int64)
    u0=p0=0
    for s,ids in zip(S,I):
        E=np.array([[pow(int(x[i]),e,p) for e in range(-1,3*s+1)] for i in ids],dtype=np.int64)
        V=inv(E,p);A[np.ix_(ids,range(u0,u0+s))]=E[:,[3*j+1 for j in range(s)]]
        P[np.ix_(range(p0,p0+s+1),ids)]=V[[3*j for j in range(s+1)]]
        u0+=s;p0+=s+1
    q0=v0=0;nonzero=0;needed=0
    for t,ids in zip(T,J):
        E=np.array([[pow(int(x[i]),e,p) for e in range(-1,3*t)] for i in ids],dtype=np.int64)
        V=inv(E,p);Q[np.ix_(range(q0,q0+t),ids)]=E[:,[3*j+1 for j in range(t)]].T
        B[np.ix_(ids,range(v0,v0+t+1))]=V[[3*j for j in range(t+1)]].T
        for i in ids:
            z=sum(pow(-1,j,p)*pow(int(x[i]),-3*j,p)*int(B[i,v0+j]) for j in range(t+1))%p
            nonzero+=z!=0;needed+=1
        q0+=t;v0+=t+1
    assert (u0,p0,q0,v0)==(u,pl,q,v)
    assert rank(np.concatenate([P,P*x],axis=0),p)==2*pl
    assert rank(np.concatenate([Q,Q*x],axis=0),p)==2*q
    assert not np.any(P@A%p) and not np.any(P@(x[:,None]*A)%p)
    assert not np.any(Q@B%p) and not np.any(Q@(x[:,None]*B)%p)
    d1=np.array([pow(int(z),-1,p) for z in x]);d2=x*x%p
    L1=P@(d1[:,None]*A%p)%p;L2=P@(d2[:,None]*A%p)%p
    R1=Q@(d1[:,None]*B%p)%p;R2=Q@(d2[:,None]*B%p)%p
    e1=np.zeros((pl,u),np.int64);e2=e1.copy();i0=j0=0
    for s in S:
        e1[i0:i0+s,j0:j0+s]=np.eye(s,dtype=np.int64)
        e2[i0+1:i0+s+1,j0:j0+s]=np.eye(s,dtype=np.int64);i0+=s+1;j0+=s
    assert np.array_equal(L1,e1) and np.array_equal(L2,e2)
    e1=np.zeros((q,v),np.int64);e2=e1.copy();i0=j0=0
    for t in T:
        e1[i0:i0+t,j0:j0+t]=np.eye(t,dtype=np.int64)
        e2[i0:i0+t,j0+1:j0+t+1]=np.eye(t,dtype=np.int64);i0+=t;j0+=t+1
    assert np.array_equal(R1,e1) and np.array_equal(R2,e2)
    # Test each kernel anti-diagonal directly in the literal diagonal equations.
    # This avoids large dense arrays, while checking the whole predicted kernel.
    K=sum(max(0,s-t) for s in S for t in T)
    D=np.zeros((r,K),dtype=np.int64);off=0;ai=0
    for i,s in enumerate(S):
        bj=0
        for j,t in enumerate(T):
            h=max(0,s-t);ids=sorted(set(I[i])&set(J[j]))
            for m,deg in enumerate(range(t,s)):
                for z in range(t+1):
                    D[ids,off+m]=(D[ids,off+m]+(-1)**z*A[ids,ai+deg-z]*B[ids,bj+z])%p
            off+=h;bj+=t+1
        ai+=s
    assert off==K
    dr=rank(D,p)
    # Additional direct full jet rank for small cases.
    if u*v<=800:
        cross=(np.einsum('ia,jb->ijab',L1,R1)+np.einsum('ia,jb->ijab',L2,R2)).reshape(pl*q,u*v)%p
        cr=rank(cross,p);assert cr==u*v-K
        diag=np.einsum('ia,ib->iab',A,B).reshape(r,u*v)%p
        jr=rank(np.concatenate([diag,cross],axis=0),p)
        assert jr==u*v-K+dr
    else:jr=u*v-K+dr
    print('shift',b,c,r,p,'k/l',k,l,'kernel',K,'diag on kernel',dr,'jet',jr,'target',u*v,'nonzero tests',nonzero,needed,flush=True)
    return P,Q,x,jr==u*v

def direct(b,c,p,P,Q,x):
    r=len(x);Y=null(P,p);Z=null(Q,p);assert Y.shape==(r,b) and Z.shape==(r,c)
    w=np.array([(pow(int(t),5,p)-pow(int(t),-1,p))%p for t in x],dtype=np.int64)
    X=np.stack([np.ones_like(x),x,x*x%p+w],axis=1)%p
    cols=[]
    for xx,y,z in zip(X,Y,Z):
        cols.extend(np.einsum('i,j,k->ijk',d,y,z).ravel() for d in np.eye(3,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',xx,d,z).ravel() for d in np.eye(b,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',xx,y,d).ravel() for d in np.eye(c,dtype=np.int64))
    rk=rank(np.stack(cols,axis=1),p)
    print('direct',b,c,p,rk,3*b*c,flush=True);return rk==3*b*c

if __name__=='__main__':
    cases=[(7,8),(12,14),(14,16),(17,20),(20,22),(21,23),(29,31),(20,24),(49,55),(90,98),(101,106)]
    ok=total=0;direct_ok=direct_total=0
    for b,c in cases:
        for p in (1013,1019):
            P,Q,x,z=factors(b,c,p);ok+=z;total+=1
            if b<=20:direct_ok+=direct(b,c,p,P,Q,x);direct_total+=1
    print('jets',ok,total,'direct',direct_ok,direct_total,flush=True)
