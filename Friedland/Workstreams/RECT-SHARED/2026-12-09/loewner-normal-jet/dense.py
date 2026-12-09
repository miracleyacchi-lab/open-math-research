import numpy as np
from numba import njit
from explore import rank

@njit
def nullspace(M,p):
    A=M.copy()%p;m,n=A.shape;k=0
    piv=np.empty(min(m,n),dtype=np.int64)
    for j in range(n):
        i=k
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        for x in range(n): A[k,x],A[i,x]=A[i,x],A[k,x]
        v=A[k,j];inv=1;ex=p-2
        while ex:
            if ex%2:inv=inv*v%p
            v=v*v%p;ex//=2
        for x in range(n):A[k,x]=A[k,x]*inv%p
        for i in range(m):
            if i==k:continue
            v=A[i,j]
            if v:
                for x in range(n):A[i,x]=(A[i,x]-v*A[k,x])%p
        piv[k]=j;k+=1
        if k==m:break
    N=np.zeros((n,n-k),dtype=np.int64);u=0;ind=0
    for j in range(n):
        if ind<k and piv[ind]==j:ind+=1;continue
        N[j,u]=1
        for i in range(k):N[piv[i],u]=-A[i,j]%p
        u+=1
    return N

def inputs(b,c,r,seed=20261209):
    rng=np.random.default_rng(seed+b*1000+c)
    t=np.arange(1,r+1,dtype=np.int64)
    U=rng.integers(0,1009,(r,b),dtype=np.int64)
    V=rng.integers(0,1009,(r,c),dtype=np.int64)
    w=rng.integers(0,1009,r,dtype=np.int64)
    return t,U,V,w

def jet(t,U,V,w,p):
    r,b=U.shape;c=V.shape[1]
    P=nullspace(U.T,p).T;Q=nullspace(V.T,p).T
    if P.shape[0]!=r-b or Q.shape[0]!=r-c: return None
    A=U@nullspace(P@(t[:,None]*U)%p,p)%p
    B=V@nullspace(Q@(t[:,None]*V)%p,p)%p
    assert not np.any(P@A%p) and not np.any(P@(t[:,None]*A)%p)
    assert not np.any(Q@B%p) and not np.any(Q@(t[:,None]*B)%p)
    assert A.shape[1]==2*b-r and B.shape[1]==2*c-r
    H=np.zeros((r,r),dtype=np.int64)
    for i in range(r):
        for j in range(i):H[i,j]=H[j,i]=int((w[i]-w[j])*pow(int(t[i]-t[j])%p,-1,p)%p)
    u,v=A.shape[1],B.shape[1]
    diag=np.einsum('ia,ib->iab',A,B).reshape(r,u*v)%p
    J=np.zeros((P.shape[0],Q.shape[0],u,v),dtype=np.int64)
    for j in range(u):
        # P H∘(A_j B_k^T) Q^T, for all k
        L=((P*A[:,j][None,:])%p)@H%p
        for k in range(v):J[:,:,j,k]=(L*B[:,k][None,:])@Q.T%p
    J=J.reshape(P.shape[0]*Q.shape[0],u*v)
    return np.vstack([diag,J]),rank(diag,p),P,Q,A,B

def tangent(t,U,V,w,eps,p):
    r,b=U.shape;c=V.shape[1];a=3
    X=np.stack([np.ones_like(t),t,(t*t+eps*w)%p],axis=1)
    cols=[]
    for x,y,z in zip(X,U,V):
        cols.extend(np.einsum('i,j,k->ijk',h,y,z).ravel()%p for h in np.eye(a,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',x,h,z).ravel()%p for h in np.eye(b,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',x,y,h).ravel()%p for h in np.eye(c,dtype=np.int64))
    return np.stack(cols,axis=1)

def test(b,c,p=1009,direct=False,seed=20261209):
    r=(3*b*c+b+c)//(b+c+1)
    t,U,V,w=inputs(b,c,r,seed)
    out=jet(t,U,V,w,p)
    if out is None: print('basis fail',b,c,p); return False
    M,rd,*_=out;rk=rank(M,p)
    print('dense',b,c,r,p,'shape',M.shape,'diag',rd,'rank',rk,flush=True)
    if direct:
        ra=rank(tangent(t,U,V,w,0,p),p);rb=rank(tangent(t,U,V,w,1,p),p)
        assert ra==3*b*c-(M.shape[1]-rd)
        print('direct',b,c,p,'conic',ra,'deform',rb,'target',3*b*c,flush=True)
    return rk==M.shape[1]
if __name__=='__main__':
    for b,c in [(5,6),(6,7),(6,8),(8,9),(10,14),(14,18),(14,20),(15,20),(15,24),(20,24),(21,24),(24,35),(25,39),(27,35),(32,39),(32,55),(35,48),(35,54),(39,50),(49,55)]:
        test(b,c,direct=b<=15)
