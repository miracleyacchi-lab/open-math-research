#!/usr/bin/env python3
"""Exact modular checks of differential rank lifting and Hessian identities."""
from itertools import product
import numpy as np

def cd(a,b):return -(-a//b)
def rref(A,p,back=True):
    A=np.array(A,dtype=np.int64,copy=True)%p; nr,nc=A.shape; piv=[];i=0
    for j in range(nc):
        if i==nr:break
        nz=np.flatnonzero(A[i:,j])
        if not len(nz):continue
        k=i+int(nz[0]);A[[i,k]]=A[[k,i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        lo=0 if back else i+1
        u=A[lo:,j].copy();
        if back:u[i]=0
        active=np.flatnonzero(u)+lo
        A[active,j:]=(A[active,j:]-A[active,j,None]*A[i,j:])%p
        piv.append(j);i+=1
    return A,piv

def rank(A,p):return len(rref(A,p,False)[1])
def null(A,p):
    R,piv=rref(A,p); nc=A.shape[1];free=[j for j in range(nc) if j not in set(piv)]
    K=np.zeros((nc,len(free)),np.int64);K[free,np.arange(len(free))]=1
    if piv:K[piv,:]=-R[:len(piv),free]%p
    assert not np.any(A@K%p)
    return K

def jac(X,Y,Z,p):
    r,a=X.shape;b=Y.shape[1];c=Z.shape[1];d=a+b+c
    J=np.zeros((a,b,c,r*d),np.int64)
    for t,(x,y,z) in enumerate(zip(X,Y,Z)):
        o=t*d
        for i in range(a):J[i,:,:,o+i]=y[:,None]*z[None,:]%p
        for j in range(b):J[:,j,:,o+a+j]=x[:,None]*z[None,:]%p
        for k in range(c):J[:,:,k,o+a+b+k]=x[:,None]*y[None,:]%p
    return J.reshape(a*b*c,r*d)

def support(a,b,r):
    S=[];sh=0
    for i in range(a):
        k=r//a+(i<r%a);S.extend((i,(sh+j)%b) for j in range(k));sh+=k
    assert len(S)==r==len(set(S));return S

def hessian(H,x,y,z,p):
    a,b,c=H.shape;B=np.zeros((a+b+c,a+b+c),np.int64)
    B[:a,a:a+b]=np.tensordot(H,z,axes=(2,0))%p
    B[:a,a+b:]=np.tensordot(H,y,axes=(1,0))%p
    B[a:a+b,a+b:]=np.tensordot(x,H,axes=(0,0))%p
    return (B+B.T)%p

def test(a,b,c,p,seed):
    r=cd(a*b*c,a+b+c-2);D=a+b+c-2;N=a*b*c;d=D+2
    S=support(a,b,r);X=np.eye(a,dtype=np.int64)[[i for i,j in S]];Y=np.eye(b,dtype=np.int64)[[j for i,j in S]]
    Z=np.array([[pow(i+1,j,p) for j in range(c)] for i in range(r)],np.int64)
    J=jac(X,Y,Z,p);L=null(J.T,p);K=null(J,p);R=N-L.shape[1]
    rng=np.random.default_rng(seed);factors=[X,Y,Z];dirs=[rng.integers(0,p,A.shape,dtype=np.int64) for A in factors]
    D1=(jac(*[(A+B)%p for A,B in zip(factors,dirs)],p)-jac(*[(A-B)%p for A,B in zip(factors,dirs)],p))*pow(2,-1,p)%p
    Dproj=L.T@D1@K%p;lift=rank(Dproj,p)
    via=np.zeros_like(Dproj)
    for l in range(L.shape[1]):
        H=L[:,l].reshape(a,b,c)
        for t in range(r):
            B=hessian(H,X[t],Y[t],Z[t],p);v=np.concatenate([x[t] for x in dirs])
            via[l]=(via[l]+v@B@K[t*d:(t+1)*d,:])%p
    assert np.array_equal(via,Dproj)
    best=None
    for eps in (1,2,3,4,5):
        new=[(A+eps*B)%p for A,B in zip(factors,dirs)];rr=rank(jac(*new,p),p)
        if rr>=R+lift:best=(eps,rr,new);break
    assert best is not None
    eps,rr,new=best
    print(f'LIFT {a}x{b}x{c} r={r} p={p} base={R}/{N} dJ_projected={lift} certified_bound={R+lift} eps={eps} actual={rr}',flush=True)
    if rr<N:
        JJ=jac(*new,p);LL=null(JJ.T,p);KK=null(JJ,p)
        prev=rank(jac(*(A[:-1] for A in new),p),p)
        assert all(rank(jac(*(np.delete(A,t,axis=0) for A in new),p),p)==prev for t in range(r))
        eta=D+prev-rr;counts=[]
        for t in range(r):
            v=KK[t*d:(t+1)*d,:]
            assert rank(v,p)-2==eta
            B=np.vstack([hessian(LL[:,l].reshape(a,b,c),*(A[t] for A in new),p) for l in range(LL.shape[1])])
            assert not np.any(B@v%p), ('sample rank not stationary',a,b,c,p)
            counts.append(d-3-rank(B,p));assert counts[-1]>=eta
        print(f'HESSIAN_IDENTITY {a}x{b}x{c} p={p} f_r={rr} f_prev={prev} eta={eta} common_nullities={counts}',flush=True)

def minrank(a,b,t):
    if a*b<=t:return None
    lo=1;hi=min(a,b)
    while lo<hi:
        m=(lo+hi)//2
        if m*(a+b-m)>t:hi=m
        else:lo=m+1
    return lo

def bounds(abc,r,k):
    caps=[]
    for i in range(3):
        a,b=[abc[j] for j in range(3) if j!=i];c=abc[i]
        rho=minrank(a-1,b-1,r-1);lam=minrank(a,b,r)
        if rho is None:return None
        assert lam is not None
        inactive=k[i]+min(k[i],lam)
        caps.append(2*rho*r-(c-k[i])*max(0,2*rho-inactive))
    D=k[0]*k[1]*k[2]+sum(x*(a-x) for a,x in zip(abc,k))-1
    return D,max(caps),caps

def arithmetic():
    for a in [3,4,5,8,10,20,30,50,100,200,500,1000]:
        r=cd(a**3,3*a-2);rho=minrank(a-1,a-1,r-1)
        if rho is None:continue
        lo=max(0,2*rho*(r-a)-3*a*a//4+1)
        print(f'CUBE n={a} r={r} rho={rho} product_lower={lo} ratio={lo/a**3:.9f}',flush=True)
    counts=excluded=0
    for a in range(3,9):
        for b in range(a,11):
            for c in range(b,min(15,(a-1)*(b-1))+1):
                abc=(a,b,c);r=cd(a*b*c,a+b+c-2)
                if bounds(abc,r,abc) is None:continue
                for k in product(*(range(2,t+1) for t in abc)):
                    if any(k[i]>k[(i+1)%3]*k[(i+2)%3] for i in range(3)):continue
                    D,L,_=bounds(abc,r,k);counts+=1;excluded+=D<L
    print('RANK_STRATUM_ARITHMETIC_SCREEN',counts,'EXCLUDED',excluded,flush=True)

if __name__=='__main__':
    arithmetic()
    for p in (101,103):
        for i,abc in enumerate(((3,3,3),(3,5,5),(4,5,6),(5,6,8),(5,7,16),(7,8,9))):test(*abc,p,43000+i)
    print('ALL_12_DIFFERENTIAL_LIFT_TESTS_PASSED',flush=True)
