"""Exact finite arithmetic controls; no synthetic record is a new UPN."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from collections import Counter
import json

C=Counter()
def fac(n):
    d={}; p=2
    while p*p<=n:
        while n%p==0: d[p]=d.get(p,0)+1; n//=p
        p+=1 if p==2 else 2
    if n>1:d[n]=d.get(n,0)+1
    return d
def divisors(n):
    a=[1]
    for p,k in fac(n).items():a=[v*p**j for v in a for j in range(k+1)]
    return sorted(a)
def phi(n):
    v=n
    for p in fac(n):v=v//p*(p-1)
    return v
def rad(n):
    v=1
    for p in fac(n):v*=p
    return v
@lru_cache(None)
def packet(b,d):
    n=2**(b*d)+1
    for c in divisors(d)[:-1]:
        q=packet(b,c);assert n%q==0;n//=q
    return n
def norm(b,d):return F(packet(b,d),2**(b*phi(d)))
def pow2(z):return F(2**z) if z>=0 else F(1,2**(-z))
for b in (1,2,4,8):
    for d0 in (1,3,5,9,15,21):
        candidates=[p for p in (7,11,13,17) if d0%p]
        for m in (1,2):
            for qs in combinations(candidates,m):
                d=d0
                for q in qs:d*=q
                t=b*d//rad(d);x=F(1,2**t);s=x**min(qs)/(1-x*x)
                r=norm(b,d)/norm(b,d0)**((-1)**m)
                assert 1-s<=r<=1/(1-s)
                C['moving_radical_controls']+=1
    for d in range(1,50,2):
        t=b*d//rad(d);x=F(1,2**t);s=x/(1-x*x);v=norm(b,d)
        assert 1-s<=v<=1/(1-s)
        assert (v>1)==(len(fac(d))%2==0)
        C['normalized_controls']+=1
        q0=packet(b,d);w=0;m=q0
        while m%5==0:w+=1;m//=5
        assert (m==1)==(b==2 and d==1)
        C['five_only_core_controls']+=1
for t in range(2,101):
    y=2**t
    lo=F(y-1,y*y-y+1)
    if t%2:assert lo>F(2,3*y-2)
    else:assert lo>F(1,3*y-1)
    C['pure_layer_gaps']+=1
for b in (2,4,8,16,32):
    for q in (3,5,7,11,13,17,19,23,29,31):
        r=min(fac(b*q+1));p=1
        while pow(q,p,r)!=1:p+=1
        assert p<=b*q and b*q%r==r-1
        for m in range(1,7):
            j=2+m*p;h=b*q**(j-1)+1
            assert h%r==0 and h>r
            C['composite_leaf_witnesses']+=1
        for U in range(10):
            k=2+(U+1)*p
            assert (k-2)//p>U
            C['multiplicity_budget_controls']+=1
for b in (1,2,4):
    for d in (1,3,5,9,15):
        Q=packet(b,d);D=b*phi(d);g=norm(b,d)
        for M in sorted(set(range(1,32,2))|{Q}):
            for z in sorted(set(range(-9,3))|{-D}):
                for sign in (-1,1):
                    U=M*pow2(z)/g**sign
                    assert (U==1)==(sign==1 and M==Q and z==-D)
                    C['limit_equality_controls']+=1
known=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},
       {2:6,3:1,5:1,7:1,13:1},
       {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]
from math import prod
for ex in known:
    assert prod(p**e+1 for p,e in ex.items())==2*prod(p**e for p,e in ex.items())
    a=ex[2];b=a&-a;u=a//b;seen=set();total=1
    for d in divisors(u):
        Q=packet(b,d);todo=[p for p in fac(Q) if p>2 and ex.get(p)==1];P=set()
        while todo:
            p=todo.pop();assert p not in P and p not in seen;P.add(p)
            todo.extend(r for r in fac(p+1) if r>2 and ex.get(r)==1)
        assert not seen&P;seen|=P
        M=prod(r**v for r,v in fac(Q).items() if r>2 and ex.get(r,0)>1)
        H=0
        for p in P:
            ff=fac(p+1);H+=ff.get(2,0)
            M*=prod(r**v for r,v in ff.items() if r>2 and ex.get(r,0)>1)
        abundance=prod((F(p+1,p) for p in P),start=F(1))
        assert Q*abundance==2**H*M
        assert 1<=abundance<2
        total*=M;C['actual_binary_packets']+=1
    C['known_upn']+=1
print(json.dumps(dict(sorted(C.items())),sort_keys=True))
