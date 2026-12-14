"""Finite exact regressions for the source-local theorem, not a proof of ESS/Capelli.
Standard library except optional independent symbolic irreducibility checks via SymPy.
"""
from itertools import combinations
from collections import Counter
from math import prod
from random import Random
rng=Random(1052)
C=Counter()

def vp(x,p):
    assert x
    x=abs(x);v=0
    while x%p==0:x//=p;v+=1
    return v

def expand(node):
    ell,h,w,children=node
    terms=[(1,ell+h,w)]
    M=1
    for child in children:
        tt,k=expand(child);M+=k
        terms=[(s*t,i+j,u+v) for s,i,u in terms for t,j,v in tt]
    terms=[(1,0,0),(-1,ell+1,0)]+terms
    assert len(terms)<=3**M
    return terms,M

def val(node):
    ell,h,w,ch=node
    p=2**h*5**w*prod(val(x) for x in ch)-1
    return 1+2**ell*(p-1)

def node(depth):
    return (rng.randrange(8),rng.randrange(1,7),rng.randrange(6),
            [node(depth-1) for _ in range(rng.randrange(3))] if depth else [])
for _ in range(500):
    forest=[node(rng.randrange(4)) for j in range(rng.randrange(4))]
    tt=[(1,0,0)]; M=0
    for n in forest:
        t,k=expand(n);M+=k
        tt=[(s*u,i+j,v+w) for s,i,v in tt for u,j,w in t]
    assert len(tt)<=3**M
    assert sum(s*2**i*5**j for s,i,j in tt)==prod(val(n) for n in forest)
    C['forest_expansion']+=1

# All finite lists sum to zero. Greedily take minimum-cardinality zero subsets;
# these are minimal vanishing blocks, including degenerate/cancellation cases.
def partition(values):
    rem=list(range(len(values))); blocks=[]
    while rem:
        for k in range(2,len(rem)+1):
            hit=next((g for g in combinations(rem,k) if sum(values[j] for j in g)==0),None)
            if hit is not None:break
        assert hit is not None
        for j in hit:rem.remove(j)
        blocks.append(hit)
    return blocks

def graph_test(B,m,u,x):
    N=len(x);b=B**m
    values=[z for v in x for z in (v,b*v)]+[-1,-B**(m*u)]
    assert sum(values)==0
    blocks=partition(values)
    G=[set() for _ in values];CC=0
    for block in blocks:
        for i,j in combinations(block,2):
            G[i].add(j);G[j].add(i)
            CC=max(CC,abs(vp(values[i],B)-vp(values[j],B)))
    for i in range(N):G[2*i].add(2*i+1);G[2*i+1].add(2*i)
    start=2*N;goal=2*N+1
    prev={start:None};queue=[start]
    for i in queue:
        for j in sorted(G[i]):
            if j not in prev:prev[j]=i;queue.append(j)
    assert goal in prev
    j=goal;path=[]
    while j is not None:path.append(j);j=prev[j]
    pair_count=sum(a//2==b//2 and a<2*N and b<2*N for a,b in zip(path,path[1:]))
    assert pair_count<=N and len(path)-1<=2*N+1
    assert m*u<=N*m+(2*N+1)*CC
    C['graph']+=1
for B in (2,5):
    for m in range(1,7):
        for u in (1,3,5,7):
            b=B**m
            x=[(-1)**i*b**i for i in range(u)]
            assert sum(x)==(B**(m*u)+1)//(b+1)
            graph_test(B,m,u,x)
            # Insert an explicit zero block, and use 5x-4x instead of x
            # to test nontrivial 2,5-unit representations.
            v=x[0];xx=[5*v,-4*v]+x[1:]
            graph_test(B,m,u,xx)
            graph_test(B,m,u,x+[2**m,-2**m])

# Rational binomial criterion hypotheses in the Fermat sequence.
for D in range(1,150):
    for t in range(2,25):
        if t<vp(D,2):continue
        r=pow(2,t,D)
        for p in range(3,D+1,2):
            if D%p==0 and all(p%j for j in range(2,int(p**0.5)+1)):
                assert r%p!=0
        if D%4==0:assert r%4==0
        C['capelli_conditions']+=1

# Independent polynomial factorization for small degrees (optional).
try:
    import sympy as sp
except ImportError:
    print('SymPy not installed: symbolic checks skipped')
else:
    Z=sp.symbols('Z');seen=set()
    for D in range(1,36):
        for t in range(max(2,vp(D,2)),11):
            r=pow(2,t,D)
            if (D,r) in seen:continue
            seen.add((D,r))
            assert sp.Poly(1+2**r*Z**D,Z,domain=sp.QQ).is_irreducible
            C['symbolic_irreducibility']+=1

# Fermat divisor order controls, small values only; no assertion of primality
# for all Fermat numbers. These are independent arithmetic checks.
for t in range(2,10):
    b=2**t;F=2**b+1
    # Known small factors found by trial division, not a complete factorization.
    for p in range(3,10000,2):
        if F%p==0 and all(p%j for j in range(2,int(p**0.5)+1)):
            assert pow(2,b,p)==p-1 and pow(2,2*b,p)==1 and (p-1)%(2*b)==0
            C['fermat_order']+=1
    assert (2**(b-1)+1)%3==0
    assert F+1==2*(2**(b-1)+1)
    C['fermat_child_identity']+=1
print(dict(sorted(C.items())))
print('PASS: finite arithmetic regressions only')
