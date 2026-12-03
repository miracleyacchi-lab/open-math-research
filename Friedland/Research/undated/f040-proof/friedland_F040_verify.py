#!/usr/bin/env python3
"""Exact regression for F040 joint-arm packing. Requires numpy/numba.
Optional --full verifies the full 7 x 15 x 22 Jacobian as well.
"""
import argparse
from math import gcd
import numpy as np
from numba import njit

@njit
def elim(M,p,inv):
    nr,nc=M.shape;r=0
    for j in range(nc):
        if r==nr: break
        k=r
        while k<nr and M[k,j]==0:k+=1
        if k==nr:continue
        if k!=r:
            for l in range(j,nc):M[k,l],M[r,l]=M[r,l],M[k,l]
        v=inv[M[r,j]]
        for l in range(j,nc):M[r,l]=M[r,l]*v%p
        for i in range(r+1,nr):
            v=M[i,j]
            if v:
                for l in range(j,nc):M[i,l]=(M[i,l]-v*M[r,l])%p
        r+=1
    return r

def rank(M,p):return elim(np.ascontiguousarray(M,dtype=np.int64)%p,p,np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64))
def cd(x,n):return (x+n-1)//n

def budget(A,B,n,m):
    a=min(A,B);d=a*n-m;k,s=divmod(d,n)
    return d>=n and (s==0 or k-1+(n+s)//gcd(n,s)<=a)

def groups(W,n,p,units,last=None):
    if not p:return []
    out=[(i,) for i,w in enumerate(W) if w==n for _ in range(p)]
    if units:
        U=list(units);g=W[U[0]];h=n//g
        if last is not None:
            assert len(last)==len(U)*p%h
            # The last chunk ends at the end of the repeated permutation.
            U=[i for i in U if i not in last]+list(last)
        S=U*p
        out += [tuple(S[j:j+h]) for j in range(0,len(S),h)]
    assert len(out)==cd(sum(W)*p,n)
    cnt=[0]*len(W)
    for G in out:
        assert len(set(G))==len(G)
        for i in G:cnt[i]+=1
    assert cnt==[p if w else 0 for w in W]
    assert all(sum(W[i] for i in G)==n for G in out[:-1])
    assert 0<sum(W[i] for i in out[-1])<=n
    return out

def construct(A,B,n,m,P,Q):
    assert A<=B and budget(A,B,n,m)
    d=A*n-m;D=B*n-m;k,s=divmod(d,n);g=gcd(n,s)
    if s:
        T=(n+s)//g;W=[n]*(k-1)+[g]*T;U=list(range(k-1,k-1+T))
    else:W=[n]*k;U=[]
    W=W+[0]*(A-len(W));V=W+[n]*(B-A)
    rH=d*Q%n;rV=D*P%n;share=bool(rH and rV and rH+rV<=n)
    H=groups(W,n,Q,U,U[:rH//g] if share else None)
    K=groups(V,n,P,U,U[rH//g:(rH+rV)//g] if share else None)
    if share: assert set(H[-1]).isdisjoint(K[-1])
    assert sum(W)==d and sum(V)==D
    assert len(H)+len(K)-share==cd(d*Q+D*P,n)
    return W,V,H,K,share

def vec(i,n):
    v=np.zeros(n,dtype=np.int64);v[i]=1;return v

def marks(W,B,n,p):
    X=[];Y=[];Z=[];lam=1
    for i,w in enumerate(W):
        poly=[1]
        for node in range(lam,lam+w):
            q=[0]*(len(poly)+1)
            for j,v in enumerate(poly):q[j]=(q[j]-node*v)%p;q[j+1]=(q[j+1]+v)%p
            poly=q
        lam+=w
        for j in range(n-w):
            z=np.zeros(n,dtype=np.int64);z[j:j+len(poly)]=poly
            X.append(vec(i,len(W)));Y.append(vec(i,B));Z.append(z)
    return np.array(X),np.array(Y),np.array(Z)

def jac(X,Y,Z,p):
    r,a=X.shape;b=Y.shape[1];c=Z.shape[1]
    M=np.empty((a*b*c,r*(a+b+c)),dtype=np.int64)
    ea=np.eye(a,dtype=np.int64);eb=np.eye(b,dtype=np.int64);ec=np.eye(c,dtype=np.int64)
    for t,(x,y,z) in enumerate(zip(X,Y,Z)):
        off=t*(a+b+c)
        M[:,off:off+a]=np.einsum('il,j,k->ijkl',ea,y,z).reshape(a*b*c,a)%p
        M[:,off+a:off+a+b]=np.einsum('i,jl,k->ijkl',x,eb,z).reshape(a*b*c,b)%p
        M[:,off+a+b:off+a+b+c]=np.einsum('i,j,kl->ijkl',x,y,ec).reshape(a*b*c,c)%p
    return M

def arm(A,B,n,m,P,Q,p):
    W,V,H,K,share=construct(A,B,n,m,P,Q)
    assert sum(V)<p and max(len(H),len(K))<p
    X,Y,Z=marks(W,B,n,p);assert len(X)==m
    X=np.pad(X,((0,0),(0,P)));Y=np.pad(Y,((0,0),(0,Q)))
    h=[];v=[]
    for l,G in enumerate(H,1):
        x=np.zeros(A+P,dtype=np.int64);x[list(G)]=1
        y=np.zeros(B+Q,dtype=np.int64);y[B:]=[pow(l,j,p) for j in range(Q)]
        h.append((x,y))
    for l,G in enumerate(K,1):
        x=np.zeros(A+P,dtype=np.int64);x[A:]=[pow(l,j,p) for j in range(P)]
        y=np.zeros(B+Q,dtype=np.int64);y[list(G)]=1
        v.append((x,y))
    if share:
        x,y=h.pop();u,w=v.pop();h.append(((x+u)%p,(y+w)%p))
    for x,y in h+v:X=np.vstack((X,x));Y=np.vstack((Y,y));Z=np.vstack((Z,np.zeros(n,dtype=np.int64)))
    mask=np.array([(i<A and j>=B) or (i>=A and j<B) for i in range(A+P) for j in range(B+Q) for k in range(n)])
    M=jac(X,Y,Z,p)[mask];r=rank(M,p)
    assert r==len(M),(A,B,n,m,P,Q,p,r,len(M))
    print('ARM_FULL',A,B,n,m,P,Q,'GF',p,'shared',int(share),'dummy',len(h+v),'rank',r,'/',len(M),flush=True)

def base(A,n,p):
    X=[vec(0,A)];Z=[vec(0,n)];m=(A-1)*(n-1)+1
    for i in range(1,A):
        for j in range(1,n):
            x=vec(i,A);x[0]=j;z=vec(j,n);z[0]=pow(i,j,p);X.append(x);Z.append(z)
    M=jac(np.array(X),np.eye(m,dtype=np.int64),np.array(Z),p);r=rank(M,p);assert r==len(M)
    print('BASE_FULL',A,m,n,p,r,flush=True)

def global_case(p,full):
    a,b,c,r,n,m=7,15,22,55,3,11
    for attempt in range(1,6):
        rng=np.random.default_rng(402026+attempt)
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,c),dtype=np.int64);Z=np.zeros((r,b),dtype=np.int64)
        for t in range(r):Z[t,t//m*n:(t//m+1)*n]=rng.integers(0,p,n,dtype=np.int64)
        ranks=[rank(jac(X,Y,Z[:,h*n:(h+1)*n],p),p) for h in range(b//n)]
        if all(v==a*c*n for v in ranks):break
    else:raise AssertionError(ranks)
    print('GLOBAL_COMMON_FACTOR_BLOCKS',p,attempt,ranks,flush=True)
    if full:
        M=jac(X,Y,Z,p);rr=rank(M,p);assert rr==a*b*c
        print('GLOBAL_ORIGINAL_FULL',p,M.shape,rr,flush=True)

def main(full):
    count=shared=0
    for n in range(2,12):
        for A in range(2,19):
            for d in range(n,A*n+1):
                m=A*n-d
                if not budget(A,A+2,n,m):continue
                for P,Q in [(0,1),(1,1),(2,3),(3,2),(5,7)]:
                    _,_,_,_,s=construct(A,A+2,n,m,P,Q);count+=1;shared+=s
    print('PACKINGS',count,'SHARED',shared,flush=True)
    for p in (1009,1013):
        for args in [(6,11,3,11,1,11),(6,11,3,10,2,4),(7,19,4,19,1,13),(8,22,4,21,3,3),(9,14,5,26,2,3),(6,9,3,8,3,4),(6,9,3,12,2,3)]:
            if budget(*args[:4]):arm(*args,p)
        base(6,3,p)
    for t in range(1001):
        a,b,c,r=7,15+30*t,22+33*t,55+110*t;Q=c-11
        assert r*(a+b+c-2)==a*b*c and a<=b<=c<=(a-1)*(b-1)
        assert 11+Q+cd(7*Q+22,3)==r
        assert 11+Q+cd(7*Q,3)+cd(22,3)==r+1
    print('FAMILY_ARITHMETIC_1001_VERIFIED',flush=True)
    global_case(101,full)
    print('F040_COMPLETE',flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--full',action='store_true');main(ap.parse_args().full)
