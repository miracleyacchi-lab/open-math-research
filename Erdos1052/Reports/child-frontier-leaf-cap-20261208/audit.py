"""Finite exact regression of the leaf-budget/child-frontier inequalities.
Not an exhaustive H2 search. Requires SymPy.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from sympy import factorint, divisors, totient, n_order, primepi
import json

def valuation(n,p):
    k=0
    while n%p==0: n//=p; k+=1
    return k

def children(p):
    f=factorint(p+1)
    if any(v!=1 for q,v in f.items() if q not in (2,5)): raise ValueError('repeat child')
    return tuple(int(q) for q in f if q not in (2,5))

def forest(R):
    S=set(); stack=list(R)
    while stack:
        p=stack.pop()
        if p in S: raise ValueError('shared label')
        S.add(p); stack.extend(children(p))
    return S

def hw(S): return sum(valuation(p+1,2) for p in S),sum(valuation(p+1,5) for p in S)
def abundance(S): return prod((F(p+1,p) for p in S),start=F(1))
def ceil_log2(x): return (x-1).bit_length()
def cutoff(A,K,t): return max(t+1,A+ceil_log2(A+K+16)+4)
def packets(a):
    b=a & -a; d=a//b
    out={}
    for f in map(int,divisors(d)):
        q=(2**(b*f)+1)//prod(q for g,(q,D) in out.items() if f%g==0)
        D=b*int(totient(f))
        assert (2**D)<4*q and q<4*2**D
        out[f]=q,D
    assert prod(q for q,D in out.values())==2**a+1
    assert sum(D for q,D in out.values())==a
    return out

counts=dict(local_sources=0,admitted_sources=0,ordinary_roots=0,root_subset_checks=0,packet_subset_checks=0,low_cut_checks=0,actual_E=0,phase_gap_checks=0,tail_checks=0,exact_threshold_checks=0)
for a in range(1,65):
    counts['local_sources']+=1
    f=factorint(2**a+1); c=int(f.get(5,0))
    if c>2 or any(v!=1 for p,v in f.items() if p!=5): continue
    R=tuple(int(p) for p in f if p!=5)
    try: S=forest(R)
    except ValueError: continue
    if abundance(S)>=2: continue
    counts['admitted_sources']+=1
    H,W=hw(S); K=c+W
    assert all(valuation(p+1,2)<=(1 if a%2==0 else 2) for p in R)
    counts['ordinary_roots']+=len(R)
    for size in range(len(R)+1):
        for r in combinations(R,size):
            T=forest(r); _,w=hw(T); C={q for p in r for q in children(p)}
            for t in range(2, max([2]+[ceil_log2(q) for q in C])+3):
                if any(q>2**t for q in C): continue
                L=[p for p in T if not children(p)]
                assert len(L)<=int(primepi(t))+w
                bound=(t+(1 if a%2==0 else 2))*(int(primepi(t))+K)+3*K
                assert prod(r)*5**c<=2**bound
                counts['root_subset_checks']+=1
    P=list(packets(a).items())
    b=a & -a
    for d,(q,D) in P:
        assert all(int(n_order(2,p))==2*b*d for p in R if q%p==0)
    for size in range(len(P)+1):
        for I in combinations(P,size):
            Q=prod(q for d,(q,D) in I); DD=sum(D for d,(q,D) in I)
            r=[p for p in R if Q%p==0]; T=forest(r); _,w=hw(T)
            Kloc=valuation(Q,5)+w
            C={q for p in r for q in children(p)}
            t=max([2]+[ceil_log2(q) for q in C])
            assert DD<=(t+4)*(int(primepi(t))+Kloc)+3*Kloc
            counts['packet_subset_checks']+=1
    for t in range(2,max([2]+[p.bit_length() for p in S])+2):
        A={p for p in S if p<=2**t}; HA,WA=hw(A)
        assert HA<=t*(int(primepi(t))+K)
        assert 2**HA*5**WA < 2**(t*(int(primepi(t))+K)+1)
        counts['low_cut_checks']+=1
        assert sum((F(1,p) for p in S-A),F(0)) <= F(2*int(primepi(t))+2*K+4,2**t)
        counts['tail_checks']+=1

for N in (60,87360,146361946186458562560000):
    f=factorint(N); a=int(f[2]); e=int(f[5]); P=set(int(p) for p in f if p not in (2,5))
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    R=[int(p) for p in factorint(2**a+1) if p!=5]; B=forest(R)
    C=forest([int(p) for p in factorint(5**e+1) if p not in (2,5)])
    assert B.isdisjoint(C) and B|C==P
    _,W=hw(B); X=valuation(2**a+1,5)+W; Y,_=hw(C); T=F(5**X,2**Y); K=X
    assert abundance(B)*(1+F(1,2**a))==T
    counts['actual_E']+=1
    for t in range(2,a+1):
        A={p for p in B if p<=2**t}; H,_=hw(A); G=T-abundance(A)
        assert F(1,2**(Y+H))<=G<F(4*int(primepi(t))+4*K+10,2**t)
        u=cutoff(Y+H,K,t)
        if a>=u: assert any(2**t<p<=2**u for p in B)
        counts['phase_gap_checks']+=1

for A in range(0,500):
    for K in range(0,100):
        u=cutoff(A,K,2)
        assert 2**(u-A)>4*u+4*K+10
        counts['exact_threshold_checks']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
