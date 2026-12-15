#!/usr/bin/env python3
"""Two joint H3 Hamiltonian-normalization specializations over F_1009."""
import os
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[k]='1'
import numpy as np
import hashlib
from random import Random
p=1009

def rightnull(H):
    # Return a full basis as columns with bottom block the identity, on one fixed chart.
    h,w=H.shape
    assert h<=w
    H=H.copy()%p
    for i in range(h):
        z=np.flatnonzero(H[i:,i])
        assert z.size
        k=i+int(z[0])
        H[[i,k]]=H[[k,i]]
        H[i]=H[i]*pow(int(H[i,i]),-1,p)%p
        # Pivot column operations to clear all other rows.
        f=H[:,i].copy();f[i]=0
        H=(H-f[:,None]*H[i:i+1])%p
    assert np.array_equal(H[:,:h],np.eye(h,dtype=np.int64))
    return np.vstack(((-H[:,h:])%p,np.eye(w-h,dtype=np.int64)))

def dots(A,B):
    # Exactly representable integers: at most 64 summands of size <= 1008^2.
    assert A.shape[1]==B.shape[0]<=64
    return (A.astype(np.float64)@B.astype(np.float64)).astype(np.int64)%p

def certify(A):
    h,w=A.shape
    assert h>=w
    A=A%p
    while w:
        n=min(w,64)
        H=A[:,:n].copy()
        I=np.arange(h)
        for i in range(n):
            z=np.flatnonzero(H[i:,i])
            assert z.size
            k=i+int(z[0])
            H[[i,k]]=H[[k,i]];I[[i,k]]=I[[k,i]]
            f=H[i+1:,i]*pow(int(H[i,i]),-1,p)%p
            H[i+1:,i:]=(H[i+1:,i:]-f[:,None]*H[i,i:])%p
        M=A[I[:n],:n]
        Mi=rightnull(np.hstack((M,-np.eye(n,dtype=np.int64))))[:n]
        assert np.array_equal(dots(M,Mi),np.eye(n,dtype=np.int64))
        old=A
        A=(old[I[n:],n:]-dots(dots(old[I[n:],:n],Mi),old[I[:n],n:]))%p
        h,w=A.shape
    return True

def witness(a,b,t,seed=7):
    L=a+b-2;c=L+t;R=(a*b*c+c+L-1)//(c+L)
    M=[(i+1)*R//a-i*R//a for i in range(a)]
    K=[b-m for m in M]
    d=[M[i]-K[(i+1)%a] for i in range(a)]
    e=[c-M[i]-M[i-1] for i in range(a)]
    assert min(K)>0 and min(d)>=0 and min(e)>0
    rng=Random(seed)
    def rand(h,w):
        return np.array([rng.randrange(p) for _ in range(h*w)],dtype=np.int64).reshape(h,w)
    B=[rand(k,m) for k,m in zip(K,M)]
    Y=[np.vstack((np.eye(m,dtype=np.int64),u)) for m,u in zip(M,B)]
    P=[np.hstack((-u,np.eye(k,dtype=np.int64)))%p for k,u in zip(K,B)]
    Z=[rand(c,m) for m in M]
    Q=[rightnull(np.hstack((Z[g],Z[g-1])).T).T for g in range(a)]
    V=[rand(a,m) for m in M]
    width=sum(k*w for k,w in zip(K,e))
    starts=np.cumsum([0]+[k*w for k,w in zip(K,e)])
    height=sum(m*(a-2+j) for m,j in zip(M,d))
    A=np.zeros((height,width),dtype=np.int64);row=0
    for h,m in enumerate(M):
        f=(h+1)%a
        F=P[f]@Y[h]%p
        W=rightnull(F).T
        assert W.shape==(d[h],m) and not np.any(F@W.T%p)
        assert all(F[:,i].any() for i in range(m))
        for g in range(a):
            if g in (h,f):continue
            T=P[g]@Y[h]%p
            X=Q[g]@Z[h]%p
            J=slice(starts[g],starts[g+1])
            A[row:row+m,J]=(T.T[:,:,None]*X.T[:,None,:]).reshape(m,-1)%p
            row+=m
        for i in range(m):
            for g in range(a):
                if g in (h,f):continue
                T=P[g]@Y[h]%p
                x=Q[g]@Z[h][:,i]%p
                v=V[h][g]
                slope=np.array([(int(v[j])-int(v[i]))*pow(j-i,-1,p)%p if i!=j else 0
                                for j in range(m)],dtype=np.int64)
                D=(W*slope[None,:])@T.T%p
                J=slice(starts[g],starts[g+1])
                A[row:row+d[h],J]=(D[:,:,None]*x[None,None,:]).reshape(d[h],-1)%p
            row+=d[h]
    assert row==height and height-width==R*(L+c)-a*b*c
    digest=hashlib.sha256(A.astype('<u2').tobytes()).hexdigest()
    assert certify(A)
    print('joint',a,b,c,'gap',t,'R',R,'M',M,'seed',seed,'rows',height,
          'rank',width,'SHA256-u16le',digest)

if __name__=='__main__':
    witness(6,39,27)
    witness(6,42,30)
