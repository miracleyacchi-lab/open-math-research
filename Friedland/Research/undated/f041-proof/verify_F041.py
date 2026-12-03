#!/usr/bin/env python3
"""F041: exact packing and literal tangent restrictions. Proof is symbolic.
Requires numpy, numba; adjacent F040 verifier supplies Jacobian and exact elimination.
"""
from math import gcd
from collections import Counter
import argparse
import numpy as np
import friedland_F040_verify as old

def cd(x,n):return -(-x//n)
def budget(A,B,n,m):
    a=min(A,B);d=a*n-m;k,s=divmod(d,n)
    return 0<=m and d>=n and (not s or k+n//gcd(n,s)<=a)

def groups(W,n,L,heavy,units,last=None):
    if not L:return []
    out=[(i,) for i,w in enumerate(W) if w==n for _ in range(L)]
    if heavy is not None:
        g=W[units[0]];K=n//g;j=W[heavy]//g
        f,rho=divmod(j*L,K)
        if last is None:last=units[:rho]
        assert len(last)==rho and len(set(last))==rho and set(last)<=set(units)
        big=[[heavy] for _ in range(L)];counter=0
        for i in units:
            times=L-f-int(i in last)
            assert 0<=times<=L
            for t in range(times):big[(counter+t)%L].append(i)
            counter+=times
        assert counter==(K-j)*L
        assert all(len(x)==K-j+1 for x in big)
        out+=list(map(tuple,big))+[tuple(units)]*f
        if rho:out.append(tuple(last))
    C=Counter(i for G in out for i in G)
    assert all(len(set(G))==len(G) for G in out)
    assert all(C[i]==(L if w else 0) for i,w in enumerate(W))
    assert len(out)==cd(sum(W)*L,n)
    assert all(sum(W[i] for i in G)==n for G in out[:-1])
    assert 0<sum(W[i] for i in out[-1])<=n
    return out

def construct(A,B,n,m,P,Q):
    assert A<=B and budget(A,B,n,m)
    d=A*n-m;D=B*n-m;k,s=divmod(d,n);g=gcd(n,s)
    if s:
        K=n//g;W=[n]*(k-1)+[s]+[g]*K;heavy=k-1;units=list(range(k,k+K))
    else:W=[n]*k;heavy=None;units=[]
    W=W+[0]*(A-len(W));V=W+[n]*(B-A)
    rH=d*Q%n;rV=D*P%n;share=bool(rH and rV and rH+rV<=n)
    H=groups(W,n,Q,heavy,units,units[:rH//g] if share else None)
    K=groups(V,n,P,heavy,units,units[rH//g:(rH+rV)//g] if share else None)
    if share:assert set(H[-1]).isdisjoint(K[-1])
    assert sum(W)==d and sum(V)==D
    assert len(H)+len(K)-share==cd(d*Q+D*P,n)
    return W,V,H,K,share

def arithmetic():
    count=shared=new=0
    for n in range(2,14):
        for A in range(2,19):
            for d in range(n,A*n+1):
                m=A*n-d
                if not budget(A,A+2,n,m):continue
                k,s=divmod(d,n);ob=not s or k-1+(n+s)//gcd(n,s)<=A
                for P,Q in ((0,1),(1,0),(1,1),(1,n-1),(2,3),(3,2),(5,7),(n+1,n+2)):
                    *_,sh=construct(A,A+2,n,m,P,Q);count+=1;shared+=sh;new+=not ob
    print('INTEGER_PACKINGS',count,'SHARED',shared,'OLD_BUDGET_FAILED',new,flush=True)
    count=0
    for n in range(3,100):
        for A0 in range(n+1,n+30):
            for h in (0,1):
                m=(A0-1)*(n-1)+1-h
                assert budget(A0,m+h,n,m);count+=1
    print('PRIOR_BASE_BUDGETS',count,flush=True)
    count=0
    for n in range(4,100):
        for P in range(1,n-2):
            for K in (1,2,10):
                t=n*K+1-P;a=n+1+P;D=n*(P+2)-1;m=n*(n-1)+1
                b=D*t-a+2;c=m*t;r=m*(b//n);A=n+1;B=m;Q=c-B
                assert b%n==0 and a<=b<=c<=(a-1)*(b-1)
                assert r*(a+b+c-2)==a*b*c
                d=A*n-m;D=B*n-m
                assert m+P*Q+cd(Q*d+P*D,n)==r
                assert m+P*Q+cd(Q*d,n)+cd(P*D,n)==r+1
                assert budget(A,B,n,m) and not old_budget(A,B,n,m)
                count+=1
    print('PERFECT_FAMILY_ONE_POINT_SAVED',count,flush=True)

def global_case(p,full):
    a,b,c,r,n,m=7,15,30,63,5,21
    rng=np.random.default_rng(412026)
    X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,c),dtype=np.int64);Z=np.zeros((r,b),dtype=np.int64)
    for t in range(r):Z[t,t//m*n:(t//m+1)*n]=rng.integers(0,p,n,dtype=np.int64)
    ranks=[old.rank(old.jac(X,Y,Z[:,h*n:(h+1)*n],p),p) for h in range(b//n)]
    assert all(v==a*c*n for v in ranks),ranks
    print('GLOBAL_7_15_30_COMMON_FACTORS',p,ranks,flush=True)
    if full:
        M=old.jac(X,Y,Z,p);rr=old.rank(M,p);assert rr==a*b*c
        print('GLOBAL_ORIGINAL_FULL',p,M.shape,rr,flush=True)

old_budget=old.budget
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--full',action='store_true');ap.add_argument('--arithmetic-only',action='store_true');args=ap.parse_args()
    arithmetic()
    if not args.arithmetic_only:
        old.construct=construct
        for p in (1009,1013):
            for z in [(5,13,4,13,1,39),(6,21,5,21,1,9),(7,31,6,31,2,4),(8,43,7,43,3,4),(7,10,5,16,2,2),(7,10,6,19,1,3),(5,8,4,10,2,2),(6,8,4,12,0,3)]:
                if budget(*z[:4]):old.arm(*z,p)
            old.base(5,4,p);old.base(6,5,p);old.base(7,6,p)
        global_case(1013,args.full)
    print('F041_REGRESSIONS_PASS',flush=True)
