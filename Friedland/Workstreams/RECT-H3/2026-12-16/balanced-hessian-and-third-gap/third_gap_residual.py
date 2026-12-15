#!/usr/bin/env python3
"""Third-gap genuine normalized overflow and ordinary cokernel ranks over F_1009."""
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

def rightinv(A):
    h,w=A.shape
    X=rightnull(np.hstack((A[:,:h],-np.eye(h,dtype=np.int64))))[:h]
    B=np.vstack((X,np.zeros((w-h,h),dtype=np.int64)))
    assert np.array_equal(A@B%p,np.eye(h,dtype=np.int64))
    return B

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
    residual=[];surplus=[];base=0
    for g in range(a):
        H=np.hstack((Z[g],Z[g-1]))
        C=rightinv(H.T).T[M[g]:]
        src=[j for j in range(a) if j not in (g,(g-1)%a)]
        T=P[g]@np.hstack([Y[j] for j in src])%p
        X=np.hstack([Z[j] for j in src])
        XR=Q[g]@X%p
        O=(T.T[:,:,None]*XR.T[:,None,:]).reshape(T.shape[1],-1)%p
        r,s=O.shape
        base+=min(r,s)
        residual.append(rightnull(O) if r<s else np.zeros((s,0),dtype=np.int64))
        lam=rightnull(O.T) if r>=s else np.zeros((r,0),dtype=np.int64)
        assert not np.any(O@residual[-1]%p) and not np.any(lam.T@O%p)
        # For every relation lambda obtain its K_g by M_{g-1} full coefficient array.
        coef=C@X%p
        surplus.append([((T*v[None,:])@coef.T)%p for v in lam.T])
    width=sum(H.shape[1] for H in residual)
    height=sum(m*j for m,j in zip(M,d))+sum(map(len,surplus))
    assert height-width==R*(L+c)-a*b*c and width>0
    A=np.zeros((height,width),dtype=np.int64)
    row=0
    for h,m in enumerate(M):
        f=(h+1)%a
        F=P[f]@Y[h]%p
        D=rightinv(F)
        W=rightnull(F).T
        assert W.shape==(d[h],m) and not np.any(F@W.T%p)
        assert all(F[:,i].any() for i in range(m))
        lifts=[D@C%p for C in surplus[f]]
        hidden=row+d[h]*m
        off=0
        for g in range(a):
            H=residual[g]
            stop=off+H.shape[1]
            if g not in (h,f) and stop>off:
                T=P[g]@Y[h]%p
                X=Q[g]@Z[h]%p
                for i in range(m):
                    v=V[h][g]
                    slope=np.array([(int(v[j])-int(v[i]))*pow(j-i,-1,p)%p if i!=j else 0
                                    for j in range(m)],dtype=np.int64)
                    B=((T.T*slope[:,None])[:,:,None]*X[:,i][None,None,:]).reshape(m,-1)%p
                    U=B@H%p
                    J=slice(off,stop)
                    A[row+i*d[h]:row+(i+1)*d[h],J]=W@U%p
                    for k,G in enumerate(lifts):A[hidden+k,J]-=G[:,i]@U
            off=stop
        row=hidden+len(lifts)
    A%=p
    assert row==height and off==width
    assert rightnull(A.T).shape==(height,height-width)
    digest=hashlib.sha256(A.astype('<u2').tobytes()).hexdigest()
    print('overflow',a,b,c,'R',R,'M',M,'seed',seed,'base',base,'rows',height,
          'rank',width,'SHA256-u16le',digest)

cases=((9,9),(10,10),(11,16),(12,12),(12,14),(19,22),(20,20),(24,24))
if __name__=='__main__':
    assert __debug__
    for a,b in cases:
        witness(a,b,3,8 if (a,b)==(20,20) else 7)
