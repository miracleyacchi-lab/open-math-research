"""Finite arithmetic regression, not a proof or enumeration of H2 solutions."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, comb, isqrt

def fac(n):
    out={};d=2
    while d*d<=n:
        while n%d==0:out[d]=out.get(d,0)+1;n//=d
        d+=1
    if n>1:out[n]=out.get(n,0)+1
    return out

def forest(n):
    v=fac(n);R={q for q,f in v.items() if q!=2 and f>=2};P={q for q,f in v.items() if q!=2 and f==1};a=v.get(2,0)
    assert prod(q**f+1 for q,f in v.items())==2*n
    sources={};parent={}
    for q,f in v.items():
        for p in P:
            count=fac(q**f+1).get(p,0)
            if count:
                assert count==1 and p not in parent
                parent[p]=q
    for p in P:
        t=p
        while t in P:t=parent[t]
        sources[p]=t
    return a,R,P,parent,sources

known=[6,60,90,87360,146361946186458562560000]
count=0; tailchecks=0;gapchecks=0
for n in known:
    a,R,P,pa,src=forest(n);S={2}|R
    # Rational, deliberately weaker bound from C_S<4^|S|.
    for M in range(3,1000):
        U=sum((F(1,p) for p in P if p>M),F(0))
        assert U*U <= F((8*4**len(S))**2,M+1);tailchecks+=1
    k=len(fac(n));assert n <= (4*k)**(2**k-1); count+=1
    # T_e rational gap for known 5-present examples only (not H2).
    v=fac(n)
    if R=={5} or (5 in v and not R):
        e=v[5];P={p for p in P if p!=5}
        T=F(2*5**e,5**e+1)
        for B in range(3,80):
            C=[p for p in P if p<=B];D=prod(C);f=prod(F(p+1,p) for p in C)
            assert f<T
            assert T-f>=F(1,5*D*D);gapchecks+=1
# Gap bound checked on synthetic rational prefixes, not actual solutions.
for D in range(1,201):
    for e in range(1,15):
        T=F(2*5**e,5**e+1);N=(T.numerator*D-1)//T.denominator
        f=F(N,D);assert f<T and T-f>=F(1,5*D*D);gapchecks+=1
# Verify exponents used in dyadic comparison without materializing giant powers.
constants=0
for B in range(3,500):
    assert 11+2*B*B<32*(B*B+1);constants+=1
    for L in (1,2,3,10,100,1000):
        assert 9+3*L+B*B<32*(B*B+L+1);constants+=1
# Actual finite packing lemma: enumerate all subsets of small universe, greedy
# construct families whose pairwise overlap is bounded, then verify injection.
packing=0
for m in range(2,11):
    for K in range(min(m,4)):
        pool=[set(t) for r in range(K+1,m+1) for t in combinations(range(m),r)]
        for seq in (pool,pool[::-1]):
            fam=[]
            for s in seq:
                if all(len(s&t)<=K for t in fam):fam.append(s)
            images={tuple(sorted(s)[:K+1]) for s in fam}
            assert len(images)==len(fam)<=comb(m,K+1);packing+=1
print('PASS known_exact_UPN',count,'tail_checks',tailchecks,'gap_checks',gapchecks,'constant_checks',constants,'packing_families',packing)
print('No H2 witnesses; finite regressions only.')
