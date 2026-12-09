"""Exact controls for coupled multipole/bridge rank."""
import numpy as np
from numba import njit
from bounds import bound, gates

@njit
def rref(M,p,allrows=True):
    A=M.copy()%p; m,n=A.shape; k=0; piv=np.empty(min(m,n),np.int64)
    for j in range(n):
        i=k
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        for l in range(j,n):A[i,l],A[k,l]=A[k,l],A[i,l]
        v=A[k,j];inv=1;e=p-2
        while e:
            if e%2:inv=inv*v%p
            v=v*v%p;e//=2
        for l in range(j,n):A[k,l]=A[k,l]*inv%p
        for i in range(0 if allrows else k+1,m):
            if i!=k:
                v=A[i,j]
                if v:
                    for l in range(j,n):A[i,l]=(A[i,l]-v*A[k,l])%p
        piv[k]=j;k+=1
        if k==m:break
    return A,piv[:k]

def rank(M,p):return len(rref(M,p,False)[1])
def null(M,p):
    E,P=rref(M,p);n=M.shape[1];J=np.array([j for j in range(n) if j not in P],dtype=np.int64)
    N=np.zeros((n,len(J)),np.int64);N[J,np.arange(len(J))]=1;N[P,:]=-E[:len(P),J]%p
    assert not np.any(M@N%p)
    return N

def expected(b,c):return (3*b*c+b+c)//(b+c+1)

def witness(b,c,prime):
    r=expected(b,c);p=r-b;q=r-c;u=2*b-r;v=2*c-r
    H=(v+q-1)//q;n=H*q-v;assert 0<=n<q and (H+2)*u<=r and r+H<prime
    rng=np.random.default_rng(20261210+1000*b+c);x=np.arange(1,r+1,dtype=np.int64)
    poles=np.array([[pow(int(i+j+1),-1,prime) for i in x] for j in range(H)],dtype=np.int64)
    funcs=np.concatenate([np.ones((1,r),np.int64),x[None,:],poles])
    F=rng.integers(0,1009,(H+2,q,n),dtype=np.int64)
    Q=np.zeros((q,r),np.int64)
    for i in range(r):
        E=np.einsum('j,jkl->kl',funcs[:,i],F)%prime
        N=null(E.T,prime);assert N.shape==(q,q-n)
        Q[:,i]=N@rng.integers(0,1009,q-n,dtype=np.int64)%prime
    S=np.concatenate([Q*f for f in funcs],axis=0)%prime
    assert not np.any(F.reshape((H+2)*q,n).T@S%prime)
    assert rank(S,prime)==r
    B=null(S[:2*q],prime);assert B.shape==(r,v)
    R=np.array([Q@(f[:,None]*B%prime)%prime for f in poles])
    assert rank(R.reshape(H*q,v),prime)==v
    assert not np.any(F[2:].reshape(H*q,n).T@R.reshape(H*q,v)%prime)
    if 2*p==(2*H-1)*u and q>=2*n:
        k=u//2;assert 2*k==u
        C=np.zeros((k,H*u),np.int64)
        C[:,0:k]=np.eye(k,dtype=np.int64);C[:,u+k:2*u]=np.eye(k,dtype=np.int64)
        L=null(C,prime).T.reshape(p,H,u).transpose(1,0,2).copy()
        assert rank(F[2:4].transpose(1,0,2).reshape(q,2*n),prime)==2*n
    else:
        L=rng.integers(0,1009,(H,p,u),dtype=np.int64)
    cross=sum(np.einsum('ia,jb->ijab',Lj,Rj) for Lj,Rj in zip(L,R)).reshape(p*q,u*v)%prime
    z=rank(cross,prime);lb=bound(u,p,v,q,H);assert z>=lb
    A=rng.integers(0,1009,(r,u),dtype=np.int64)
    K=np.concatenate([f[:,None]*A%prime for f in funcs],axis=1)
    _,I=rref(K.T,prime);assert len(I)==(H+2)*u
    M=K[I];E,_=rref(np.concatenate([M,np.eye(len(I),dtype=np.int64)],axis=1),prime)
    inv=E[:,len(I):];assert np.array_equal(M@inv%prime,np.eye(len(I),dtype=np.int64))
    want=np.concatenate([np.zeros((p,2*u),np.int64)]+list(L),axis=1)
    P0=np.zeros((p,r),np.int64);P0[:,I]=want@inv%prime;assert np.array_equal(P0@K%prime,want%prime)
    diag=np.einsum('ia,ib->iab',A,B).reshape(r,u*v)%prime
    assert rank(np.concatenate([diag,cross],axis=0),prime)==u*v
    N=null(K[:,:2*u].T,prime)
    P=(P0+rng.integers(0,1009,(p,N.shape[1]),dtype=np.int64)@N.T)%prime
    assert rank(np.concatenate([P,P*x],axis=0),prime)==2*p
    J=sum(np.einsum('ia,jb->ijab',P@(f[:,None]*A%prime)%prime,Rj) for f,Rj in zip(poles,R)).reshape(p*q,u*v)%prime
    jr=rank(np.concatenate([diag,J],axis=0),prime);assert jr==u*v
    print('actual',b,c,r,prime,'H,n',H,n,'cross',z,'lower',lb,'jet',jr,'columns',u*v,flush=True)
    return True

if __name__=='__main__':
    import sys
    cases=[(30,35),(31,37),(34,46),(43,52),(55,64)]
    if len(sys.argv)>1:cases=[tuple(map(int,sys.argv[1:3]))]
    for b,c in cases:
        old,new,_=gates(b,c);assert new and not old
        for prime in (1009,1013):witness(b,c,prime)
