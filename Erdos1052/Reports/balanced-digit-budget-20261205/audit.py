#!/usr/bin/env python3
"""Exact finite regressions, not a proof of Matveev or H2."""
import json
from collections import defaultdict
from math import prod


def balanced(n):
    out=[]; i=0
    while n:
        q,r=divmod(n,5)
        if r>2: q,r=q+1,r-5
        if r: out.append((i,r))
        n=q; i+=1
    return out[::-1]


def val5(n):
    assert n>0
    k=0
    while n%5==0: n//=5; k+=1
    return k


def verify_q(n,m):
    C=2**m+1 if m else 1
    Q,rem=divmod(2**n+1,C); assert rem==0 and Q%2==1 and Q>1
    ds=balanced(Q); assert sum(d*5**z for z,d in ds)==Q
    W=ds[0][0]; assert W<=n and ds[-1][0]==val5(Q)<=n.bit_length()+1
    assert 5**W<2*Q<5**(W+1)
    if n%4==2: assert val5(2**n+1)==1+val5(n//2)
    else: assert val5(2**n+1)==0
    s=len(ds); b=n.bit_length(); U=2**45*(b+1)
    assert n<U**(2*s if m else s)
    P=0; first=second=0
    for j,(z,d) in enumerate(ds):
        P+=d*5**z
        D=W-z; A=P//5**z
        assert P%5**z==0 and 0<A<5**(D+1)
        assert 5**W<2*P<5**(W+1)
        assert Q<5*P
        if m:
            r=abs(2**(n-m)-P); assert r>0
            t=min(m,W-ds[j+1][0]) if j+1<s else m
            assert r*2**t<10*P
            first+=1
        r=abs(2**n-C*P); assert r>0
        if j+1<s:
            dnext=W-ds[j+1][0]
            assert abs(Q-P)*5**dnext<5*P
            assert r*5**dnext<7*C*P
            second+=1
    return s,first,second


def convolve(A,B):
    out=defaultdict(int)
    for x,u in A.items():
        for y,v in B.items(): out[x+y]+=u*v
    return {i:c for i,c in out.items() if c}


def forest(seed,N):
    # All labels positive odd; primality/distinctness deliberately not assumed.
    children=[[] for _ in range(N)]; roots=[]
    h=[1+(seed*17+v*7)%6 for v in range(N)]
    w=[(seed*31+v*11)%15 for v in range(N)]
    for v in range(N):
        p=(seed*13+v*5+v*v)%(v+1)
        if p==v: roots.append(v)
        else: children[p].append(v)
    vals=[0]*N; polys=[{} for _ in range(N)]; counts=[0]*N
    for v in range(N-1,-1,-1):
        P={0:1}
        for u in children[v]: P=convolve(P,polys[u])
        P={j+w[v]:c*2**h[v] for j,c in P.items()}
        P[0]=P.get(0,0)-1
        polys[v]={j:c for j,c in P.items() if c}
        counts[v]=1+prod(counts[u] for u in children[v])
        vals[v]=2**h[v]*5**w[v]*prod(vals[u] for u in children[v])-1
        assert sum(c*5**j for j,c in polys[v].items())==vals[v]
    P={0:1}
    for v in roots: P=convolve(P,polys[v])
    c=seed%4; Q=5**c*prod(vals[v] for v in roots)
    assert sum(z*5**(j+c) for j,z in P.items())==Q
    H=sum(h); I=prod(counts[v] for v in roots)
    assert I<=2**N and N<=H
    assert sum(abs(d) for _,d in balanced(Q))<=4*(H+1)*I
    return Q,H,I


def cutoff(L):
    j=0
    while 2**j-1<L*(46+j): j+=1
    return j


def main():
    carry=0
    for x in range(-10000,10001):
        q,r=divmod(x+2,5); r-=2
        assert 5*q+r==x and -2<=r<=2 and abs(q)+abs(r)<=abs(x)
        carry+=1
    assert 28**2*30**12*3**9<25*2**82
    assert 14*30**5*2**5<5*2**41  # shorter form, deliberately loose
    count=digits=first=second=0
    for n in range(1,501):
        s,f,t=verify_q(n,0); count+=1; digits+=s; first+=f; second+=t
    for m in range(1,61):
        for r in range(3,16,2):
            s,f,t=verify_q(m*r,m); count+=1; digits+=s; first+=f; second+=t
    trees=nodes=0
    for seed in range(1,201):
        N=seed%13
        forest(seed,N); trees+=1; nodes+=N
    gaps=0
    for D in range(1,100):
        for H in range(-20,21):
            L=-D*H
            if abs(L)<D: assert H==0 and L==0
            gaps+=1
    caps=[]
    for K in [0,1,2,3,5,10,20,50,100]:
        S=4*(K+1)*2**K; L=2*S; j=cutoff(L)
        assert 2**j-1>=L*(46+j)
        if j: assert 2**(j-1)-1<L*(45+j)
        for i in range(j,j+32): assert 2**i-1>=L*(46+i)
        caps.append({'K':K,'S':str(S),'j0':j,'log2_cap':str(2**j)})
    print(json.dumps({'carry':carry,'source_cases':count,'nonzero_digits':digits,
        'first_phase':first,'second_phase':second,'forest_cases':trees,'forest_nodes':nodes,
        'gap_cases':gaps,'constant_checks':2,'caps':caps},sort_keys=True))

if __name__=='__main__': main()
