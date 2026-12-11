#!/usr/bin/env python3
"""Finite exact controls for the external-incidence and dyadic screen lemmas.
Analytic estimates and inherited gap are not verified by these tests.
"""
from fractions import Fraction
from collections import Counter
from math import prod, gcd, lcm

def factor(n):
    d=2; out={}
    while d*d<=n:
        while n%d==0: out[d]=out.get(d,0)+1; n//=d
        d+=1 if d==2 else 2
    if n>1: out[n]=1
    return out

def v2(f):
    return (f & -f).bit_length()-1

def exact_upn(f):
    assert prod(q**e+1 for q,e in f.items())==2*prod(q**e for q,e in f.items())
    H={q for q,e in f.items() if q==2 or e>=2}
    P=set(f)-H
    rows={q:factor(q**e+1) for q,e in f.items()}
    owner={}
    for p in P:
        suppliers=[q for q,row in rows.items() if p in row]
        assert len(suppliers)==1 and rows[suppliers[0]][p]==1
        owner[p]=suppliers[0]
    def root(p):
        seen=set()
        while p in P:
            assert p not in seen; seen.add(p); p=owner[p]
        assert p in H
        return p
    leaves={p for p in P if not (set(rows[p])&P)}
    groups={q:{q}|{p for p in P if root(p)==q} for q in H}
    charges={q:Counter() for q in H}
    for q,G in groups.items():
        for p in G: charges[q].update({r:w for r,w in rows[p].items() if r in H})
    for q in H:
        if q==2: continue
        x=sum(charges[s][q] for s in H-{q}); y=charges[q][2]
        u=prod(r**w for r,w in charges[q].items() if r not in {2,q})
        T=prod(Fraction(p**f[p]+1,p**f[p]) for p in groups[q])
        assert T==Fraction(2**y*u,q**x) and 1<T<2 and x>=1
        m0=sum(q in rows[p] for p in leaves&groups[q]); m1=sum(q in rows[p] for p in leaves-groups[q])
        assert m0<=y and m1<=x and 2**(y-1)<q**x
        assert m0+m1<=x+y
    assert prod(prod(Fraction(p**f[p]+1,p**f[p]) for p in G) for G in groups.values())==2
    return len(H)-1, len(leaves)

# Known UPNs factorized directly except largest (small prime factors only).
counts=Counter()
for n in [6,60,90,87360,146361946186458562560000]:
    h,l=exact_upn(factor(n)); counts['known_upn']+=1; counts['odd_hubs']+=h; counts['leaves']+=l

# Verify exact order screening and its converse for many odd exponents.
primes=[p for p in range(3,250,2) if factor(p)=={p:1}]
for ell in primes:
    for r in range(5):
        if (ell-1)%(2**(r+1)): continue
        A={u for u in range(1,ell) if pow(u,2**r,ell)==ell-1}
        assert len(A)==2**r; counts['order_classes']+=1
        for u in range(1,ell):
            for odd in [1,3,5,7,9,15,21]:
                if u in A:
                    assert pow(u,2**r*odd,ell)==ell-1
                counts['power_checks']+=1
# Direct CRT counting over manageable product moduli (not asymptotic density).
for L in [(3,5,7),(5,13,17),(3,7,11,13),(7,13,17)]:
    M=prod(L); phi=prod(ell-1 for ell in L)
    for r in range(4):
        expected=prod(ell-1-(2**r if (ell-1)%(2**(r+1))==0 else 0) for ell in L)
        actual=sum(gcd(u,M)==1 and all((ell-1)%(2**(r+1))!=0 or pow(u,2**r,ell)!=ell-1 for ell in L) for u in range(M))
        assert actual==expected
        assert Fraction(actual,phi)==prod(Fraction(ell-1-(2**r if (ell-1)%(2**(r+1))==0 else 0),ell-1) for ell in L)
        counts['CRT_counts']+=1
# Exact external-incidence comparison over synthetic rational transfer groups.
# These are NOT UPNs, and do not assert existence of groups with such parameters.
for q in primes:
    for x in range(1,20):
        for u in [1,3,5,7,15,31,63,127]:
            for y in range(1,(q**x).bit_length()+2):
                T=Fraction(2**y*u,q**x)
                if 1<T<2:
                    assert 2**(y-1)<q**x
                    for m0,m1 in [(0,0),(y,0),(0,x),(y,x)]:
                        assert m0+m1<=x+y
                        # exact consequence of m-1 < x(1+log_2 q)
                        assert (m0+m1-1-x<0 or 2**(m0+m1-1-x)<q**x)
                        counts['incidence_controls']+=1
                    counts['synthetic_transfer_groups']+=1
print(dict(sorted(counts.items())))

# All odd-hub cuts: cancellation and distinct mixed-leaf count.
# Reconstruct independently using a downward traversal from hub rows.
from itertools import combinations
cut_count=0
for n in [6,60,90,87360,146361946186458562560000]:
    f=factor(n); H={q for q,e in f.items() if q==2 or e>=2}; P=set(f)-H
    rows={q:factor(q**e+1) for q,e in f.items()}
    groups={q:{q} for q in H}
    for q in H:
        pending=list(set(rows[q])&P)
        while pending:
            p=pending.pop(); assert p not in groups[q]; groups[q].add(p)
            pending.extend(set(rows[p])&P)
    leaves={p for p in P if not set(rows[p])&P}
    odd=sorted(H-{2})
    for j in range(1,len(odd)+1):
        for ss in combinations(odd,j):
            S=set(ss); G=set.union(*(groups[q] for q in S))
            cin=Counter()
            for p in set(f)-G:
                cin.update({r:w for r,w in rows[p].items() if r in S})
            cout=Counter()
            for p in G:
                cout.update({r:w for r,w in rows[p].items() if r in H-S})
            I=prod(r**w for r,w in cin.items()); O=prod(r**w for r,w in cout.items())
            T=prod(Fraction(p**f[p]+1,p**f[p]) for p in G)
            assert T==Fraction(O,I) and 1<T<2
            L=sum(bool(set(rows[p])&S) for p in leaves)
            W=sum(w*(r.bit_length()-1) for r,w in cin.items())
            assert L<=sum(cin.values())+cout[2]
            assert L<=1+3*W
            cut_count+=1
print('actual_odd_hub_cuts',cut_count)
