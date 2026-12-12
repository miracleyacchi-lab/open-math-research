#!/usr/bin/env python3
"""Exact finite regression checks for the periodic ancestor-charge theorem.
Requires SymPy. Tests are NOT a proof of the theorem or a search for H2 solutions.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod, lcm, isqrt
import json
from sympy import factorint, primerange

@lru_cache(None)
def fac(n):
    return {int(p): int(e) for p,e in factorint(n).items()}

def v(n,b):
    k=0
    while n%b==0:
        k+=1;n//=b
    return k

def abundance(xs):
    return prod((F(x+1,x) for x in xs),start=F(1))

def ancestors(B,par):
    A=set(B)
    for x in B:
        while x in par:
            x=par[x];A.add(x)
    return A

def path_partition(ch):
    selected={x: min(ys) for x,ys in ch.items() if ys}
    used=set(selected.values())
    paths=[]
    for x in ch:
        if x in used:continue
        p=[x]
        while p[-1] in selected:p.append(selected[p[-1]])
        paths.append(p[::-1])
    assert sorted(x for p in paths for x in p)==sorted(ch)
    assert all(not ch[p[0]] for p in paths)
    assert all(y-1>=2*(x-1) for p in paths for x,y in zip(p,p[1:]))
    return paths

c=Counter()

def forest_checks(ch,S):
    m=len(S); C=16*4**m; U=8*4**m
    xs=set(ch); par={}
    assert abundance(xs)<2
    assert sum((F(1,x) for x in xs),F(0))<1
    for x,ys in ch.items():
        for y in ys:
            assert y in xs and y not in par;par[y]=x
        z=(x+1)//prod(ys)
        assert z%2==0 and z*prod(ys)==x+1 and set(fac(z))<=S
    paths=path_partition(ch)
    c['path_partitions']+=1;c['paths']+=len(paths)
    # Rational upper enclosure for the inverse square-root sum.
    scale=10**6
    upper=sum(isqrt(scale*scale//(x-1))+1 for x in xs)
    assert upper<=U*scale;c['rankin_checks']+=1
    for b in sorted(S):
        hs={x:v(x+1,b) for x in xs}
        ds={x:(x+1)//b**hs[x] for x in xs}
        for t in range(2,max(hs.values(),default=0)+1):
            B={x for x in xs if hs[x]>=t}
            if not B:continue
            R=sum((F(b**t,x+1) for x in B),F(0))
            assert R<=1+2**m;c['mass_checks']+=1
            A=ancestors(B,par)
            assert 1-1/abundance(A)<2*R;c['ancestor_path_checks']+=1
            for L in (1,2,4):
                tail=sum((F(b**t,x+1) for x in B if hs[x]>=t+L),F(0))
                assert tail<=F(1+2**m,b**L);c['height_tail_checks']+=1
            for D0 in (1,2,4,10,30,100):
                D=D0**2
                tail=sum((F(b**t,x+1) for x in B if ds[x]>D),F(0))
                assert tail<=F(C,D0);c['cofactor_tail_checks']+=1
    return par

# Genuine finite local prime forests, not asserted to be full UPN forests.
def local_tree(root,S):
    ch={};used=set();todo=[root]
    while todo:
        x=todo.pop()
        if x in used:return None
        used.add(x)
        ff=fac(x+1)
        ys=[]
        for q,k in ff.items():
            if q in S:continue
            if k!=1:return None
            ys.append(q)
        ch[x]=ys;todo.extend(ys)
    if abundance(ch)>=2:return None
    return ch

for S in ({2,5},{2,3},{2,3,7}):
    for p0 in primerange(3,5000):
        p=int(p0)
        if p in S:continue
        ch=local_tree(p,S)
        if ch is not None:
            c['local_prime_forests']+=1;forest_checks(ch,S)

# All five known UPNs; include extra hubs to test prime-power and moving-base cases.
for n in (6,60,90,87360,146361946186458562560000):
    fs=fac(n); comps={p:p**k for p,k in fs.items()}
    nxt={p:fac(x+1) for p,x in comps.items()}
    assert prod(x+1 for x in comps.values())==2*n
    assert set().union(*(set(f) for f in nxt.values()))==set(fs)
    S0={2}|{p for p in fs if p!=2 and sum(p in f for f in nxt.values())>1}
    extras=sorted(set(fs)-S0)
    profiles=[S0]+[S0|set(I) for j in (1,2) for I in combinations(extras,j)]
    c['known_upn']+=1
    for S in profiles:
        ch={comps[p]:[comps[q] for q in nxt[p] if q not in S] for p in fs if p not in S}
        par=forest_checks(ch,S);c['actual_hub_profiles']+=1
        for b in S:
            roots=[comps[q] for q in nxt[b] if q not in S]
            D=set();todo=roots[:]
            while todo:
                x=todo.pop();assert x not in D;D.add(x);todo.extend(ch[x])
            N=fs[b];Q=b**N+1
            assert (Q*abundance(D)).denominator==1
            near={s:[] for s in (1,2,3)}
            for t in range(2,max((v(x+1,b) for x in D),default=0)+1):
                B={x for x in D if v(x+1,b)>=t}
                A=ancestors(B,par);assert A<=D
                H=sum(v(x+1,b) for x in A)
                I=Q*abundance(A);assert I.denominator==1 and v(I.numerator,b)==H
                assert I>b**N
                c['actual_source_ancestor_cuts']+=1
                if H<=N:
                    assert I>=b**N+b**H
                    assert b**t*(1-1/abundance(A))>=F(b**t-1,b**(N-H)+1)
                    c['actual_gap_checks']+=1
                else:
                    assert 1-1/abundance(A)>=F(1,4)
                    c['overspent_source_controls']+=1
                for s in near:
                    if N-H>t+s:continue
                    L=s+len(S)+6;B0=(64*16*4**len(S)*b**s)**2
                    assert any(t<=v(x+1,b)<t+L and (x+1)//b**v(x+1,b)<=B0 for x in D)
                    near[s].append(t);c['near_saturation_witness_checks']+=1
            for s,ts in near.items():
                L=s+len(S)+6;B0=(64*16*4**len(S)*b**s)**2
                assert len(ts)<=L*(B0+sum(not ch[x] for x in D))
                c['near_saturation_count_checks']+=1
                if S=={2,5} and b==2 and 5 in fs and ts:
                    T=max(v(x+1,b) for x in D)
                    assert len(ts)<=L*(B0+fs[5]+len(list(primerange(2,T+L))))
                    c['single_five_count_checks']+=1

# Common periodic compositeness, including pure prime-power labels.
# Use small surrogate windows/cutoffs and compute a much smaller common period
# than the explicit factorial bound. Test exact p-adic valuation modulo r^(f+1).
for b in (2,3,5,7,11,13):
    for D in (2,5,12,25):
        for W in (1,3,5):
            fixtures=[];period=1;M=b**(W+1)*D
            for j in range(2,W+2):
                for d in range(1,D+1):
                    if (b*d)%2:continue
                    seed=b**j*d-1
                    r,f=next(iter(fac(seed).items()));mod=r**(f+1)
                    phi=(r-1)*r**f
                    assert r!=b and mod<=M*M and phi<=M*M
                    period=lcm(period,phi)
                    fixtures.append((j,d,seed,r,f,mod))
            for j,d,seed,r,f,mod in fixtures:
                for k in (1,2,3):
                    h=j+k*period
                    z=(pow(b,h,mod)*d-1)%mod
                    assert z==seed%mod and v(z,r)==f and h>j
                    c['common_period_valuation_checks']+=1
            c['period_profiles']+=1

# Explicit symbolic constants, without constructing their factorial periods.
for m in range(1,13):
    C=16*4**m
    for b in (2,3,5,7,11,19):
        for s in range(1,26):
            L=s+m+6;D0=64*C*b**s
            upper=F(1+2**m,b**L)+F(C,D0)
            assert upper<=F(3,64*b**s)
            for t in range(2,14):
                lower=F(b**t-1,b**(t+s)+1)
                assert lower>=F(3,5*b**s)>2*upper
                c['constant_margin_checks']+=1
            c['constant_profiles']+=1

print(json.dumps(dict(sorted(c.items())),sort_keys=True))
print('PASS. Finite arithmetic regressions; no H2 witness, no nonempty actual cut at the huge guaranteed progression.')
