#!/usr/bin/env python3
"""Exact regression checks, not substitutes for the all-parameter proof."""
from math import gcd
import numpy as np
from numba import njit

@njit
def rankmod(M, P, inv):
    M=M.copy(); nr,nc=M.shape; r=0
    for j in range(nc):
        if r==nr:break
        k=r
        while k<nr and M[k,j]==0:k+=1
        if k==nr:continue
        for h in range(j,nc): M[r,h],M[k,h]=M[k,h],M[r,h]
        v=inv[M[r,j]]
        for h in range(j,nc):M[r,h]=M[r,h]*v%P
        for i in range(r+1,nr):
            v=M[i,j]
            if v:
                for h in range(j,nc):M[i,h]=(M[i,h]-v*M[r,h])%P
        r+=1
    return r

def rank(M,P):return rankmod(M%P,P,np.array([0]+[pow(i,-1,P) for i in range(1,P)],dtype=np.int64))

def original(a,b,n,x,y,z,P):
    r=len(x); M=np.zeros((a,b,n,r*(a+b+n)),dtype=np.int64)
    for t in range(r):
        off=t*(a+b+n)
        for i in range(a):M[i,:,:,off+i]=y[t,:,None]*z[t,None,:]%P
        for j in range(b):M[:,j,:,off+a+j]=x[t,:,None]*z[t,None,:]%P
        for l in range(n):M[:,:,l,off+a+b+l]=x[t,:,None]*y[t,None,:]%P
    return M.reshape(a*b*n,-1)

def packing(d,n):
    assert d>=n>=1
    k,s=divmod(d,n); g=gcd(d,n); p=n//g
    if not s:return [n]*k,[(i,) for i in range(k)]
    weights,groups=packing(n+s,s)
    offset=k-1
    out=[(i,) for i in range(offset) for _ in range(p)]
    out += [tuple(offset+i for i in range(len(weights)) if i not in set(G)) for G in groups]
    return [n]*offset+weights,out

def verify_pack(d,n,W,G):
    g=gcd(d,n); p=n//g;q=d//g
    assert sum(W)==d and all(0<w<=n for w in W)
    assert len(G)==q
    counts=[0]*len(W)
    for group in G:
        assert len(set(group))==len(group) and sum(W[i] for i in group)==n
        for i in group:counts[i]+=1
    assert counts==[p]*len(W)

def explicit_increment(a,n,m,P,W=None,G=None):
    d=a*n-m;g=gcd(n,d); p=n//g;q=d//g
    if W is None:W,G=packing(d,n)
    verify_pack(d,n,W,G); assert len(W)<=a
    weights=W+[0]*(a-len(W)); X=[];Z=[];u=1
    for i,w in enumerate(weights):
        coeff=[1]
        for node in range(u,u+w):
            new=[0]*(len(coeff)+1)
            for k,v in enumerate(coeff):new[k]=(new[k]-node*v)%P;new[k+1]=(new[k+1]+v)%P
            coeff=new
        u+=w
        for k in range(n-w):
            z=[0]*n;z[k:k+len(coeff)]=coeff
            X.append([int(j==i) for j in range(a)]);Z.append(z)
    assert len(X)==m
    X=np.array(X,dtype=np.int64).reshape(m,a); Z=np.array(Z,dtype=np.int64).reshape(m,n)
    D=np.array([[int(i in group) for i in range(a)] for group in G],dtype=np.int64)
    Y=np.array([[pow(l+1,j,P) for j in range(p)] for l in range(q)],dtype=np.int64)
    M=np.zeros((m*p+n*q,a*n*p),dtype=np.int64)
    Wmat=(X[:,:,None]*Z[:,None,:]).reshape(m,a*n)%P
    for j in range(p):
        M[j*m:(j+1)*m,j*a*n:(j+1)*a*n]=Wmat
        for l in range(q):
            for k in range(n): M[m*p+l*n+k,j*a*n+k:(j+1)*a*n:n]=D[l]*Y[l,j]%P
    rr=rank(M,P);assert rr==a*n*p
    print('INCREMENT',a,n,m,'p,q',p,q,'weights',W,'GF',P,'rank',rr,'/',a*n*p,flush=True)

def explicit_base(a,n,q,P):
    assert q in (0,1) and a>=n+1
    m=(a-1)*(n-1)+1-q; b0=m+q;r0=m+q*a
    x=np.zeros((r0,a),dtype=np.int64); y=np.zeros((r0,b0),dtype=np.int64); z=np.zeros((r0,n),dtype=np.int64)
    s=0
    for i in range(1,a):
        for j in range(1,n):
            x[s,0]=j;x[s,i]=1; z[s,0]=pow(i,j,P);z[s,j]=1;y[s,s]=1
            if q==1:
                target=1+(i-1+j)%(a-1);y[m+target,s]=1
            s+=1
    if q==0:
        x[s,0]=z[s,0]=y[s,s]=1
    else:
        for l in range(a):x[m+l,l]=1;y[m+l,m]=1
    J=original(a,b0,n,x,y,z,P); rr=rank(J,P)
    assert rr==a*b0*n,(a,n,q,P,rr,a*b0*n)
    print('BASE',a,n,q,'GF',P,J.shape,'rank',rr,flush=True)

def global_case(a,n,L,q,P):
    m=(a-1)*(n-1)+1-q; b=n*L;d=a*n-m
    assert m*(a+b-2)%d==0
    c=m*(a+b-2)//d;r=m*L
    assert a<=b<=c<=(a-1)*(b-1)
    assert r*(a+b+c-2)==a*b*c
    rng=np.random.default_rng(20261202+a*1000+n*10+q+L)
    for attempt in range(1,6):
        x=rng.integers(0,P,(r,a),dtype=np.int64);y=rng.integers(0,P,(r,c),dtype=np.int64);z=np.zeros((r,b),dtype=np.int64)
        for k in range(L):z[k*m:(k+1)*m,k*n:(k+1)*n]=rng.integers(0,P,(m,n),dtype=np.int64)
        J=original(a,c,b,x,y,z,P); rr=rank(J,P)
        if rr==a*b*c:
            print('GLOBAL',a,b,c,'r',r,'GF',P,'rank',rr,'attempt',attempt,flush=True);return
    raise AssertionError((a,n,L,q,P,rr))

if __name__=='__main__':
    count=0
    for n in range(1,31):
        for d in range(n,4*n+1):
            verify_pack(d,n,*packing(d,n));count+=1
    print('PACKING_INTEGER_CHECKS',count,flush=True)
    count=0
    for n in range(2,41):
        for a in range(n+1,81):
            for q in (0,1):
                d=a+n-2+q;W,G=packing(d,n);assert len(W)<=a;count+=1
    print('ROW_BUDGET_CHECKS',count,flush=True)
    for P in (1009,1013):
        for a,n in [(4,3),(5,3),(5,4),(6,5),(7,4)]:
            for q in (0,1):
                m=(a-1)*(n-1)+1-q
                explicit_increment(a,n,m,P)
                explicit_base(a,n,q,P)
        explicit_increment(5,6,20,P)
        explicit_increment(5,9,30,P)
        W=[3,3,2,1,1,1]; G=[(0,1)]
        G += [(i,2,3+j) for i in (0,1) for j in range(3)]
        G += [(i,3,4,5) for i in (0,0,1,1)]
        explicit_increment(6,6,25,P,W,G)
    global_case(5,3,3,0,1009)
    global_case(6,5,2,1,1009)
    print('ALL_F038_CHECKS_PASSED',flush=True)
