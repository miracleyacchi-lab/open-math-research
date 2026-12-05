"""Exact finite checks for PrimeReuseRay. No H2 solutions are claimed."""
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd
import json
from sympy import primerange, factorint

counts = dict(paths=0, telescoping=0, residual_steps=0, bounded_edges=0,
              positive_exits=0, negative_exits=0, graph_edges=0,
              graph_indegrees=0, affine_cycles=0, finite_screen_rows=0,
              repeated_31=0, core_subset_controls=0)
for p0 in range(2, 9):
    for word in product(range(2, 6), repeat=5):
        p=[p0]; A=[1]
        for m in word:
            p.append(m*p[-1]-1); A.append(m*A[-1])
        x=[F(v,a) for v,a in zip(p,A)]
        counts['paths'] += 1
        for i,m in enumerate(word):
            assert x[i]-x[i+1] == F(1,A[i+1])
            assert 0 <= x[i]-x[-1] <= F(1,A[i])
            counts['telescoping'] += 1
        # Targets near starting value, including exact prefixes as excluded controls.
        for V in range(1,5):
            for U in range(V*(p0-1),V*p0+1):
                z=[V*v-U*a for v,a in zip(p,A)]
                for i,m in enumerate(word):
                    assert z[i+1]==m*z[i]-V
                    counts['residual_steps']+=1
                    if 1<=z[i]<=V and 1<=z[i+1]<=V:
                        assert m<=2*V
                        counts['bounded_edges']+=1
                    if 1<=z[i]<=V and z[i+1]>V:
                        m0=2*V//z[i]+1
                        assert m>=m0 and m0<=2*V+1
                        lo=F(m*z[i]-2*V,V*m*A[i])
                        assert lo>=F(1,V*m0*A[i])
                        assert x[-1]-F(U,V)>=lo
                        counts['positive_exits']+=1
                    if 1<=z[i]<=V and z[i+1]<0:
                        assert m<=V
                        assert F(U,V)-x[-1]>=F(1,V*V*A[i])
                        counts['negative_exits']+=1

def remove_s(n,S):
    for r in S:
        while n%r==0: n//=r
    return n
# Finite graph: independently enumerate all states and small multipliers,
# then compare with predecessor obtained by stripping the S-part.
for V in range(1,61):
    ps=list(primerange(2,2*V+1))
    sets=[(),tuple(ps),tuple(ps[::2]),tuple(ps[1::2])]
    sets += [(r,) for r in ps]
    sets += list(combinations(ps[:5],2))
    for S in set(sets):
        g=V//remove_s(V,S); D=V//g
        states=[u for u in range(1,D+1) if remove_s(u,S)==u]
        pred={u:[] for u in states}
        for u in states:
            for m in range(2,2*V+1):
                if remove_s(m,S)!=1: continue
                v=m*u-D
                if v in pred:
                    pred[v].append((u,m)); counts['graph_edges']+=1
        for v,edges in pred.items():
            assert len(edges)<=1
            if edges:
                assert edges[0]==(remove_s(v+D,S),(v+D)//remove_s(v+D,S))
            counts['graph_indegrees']+=1
# Affine period map mod arbitrary composite or prime p: prove finite regressions by iteration.
for p in range(2,101):
    for M in range(2,20):
        if gcd(p,M)!=1: continue
        for C in (1,2,7,M-1):
            a=0; seen=set()
            for i in range(1,p+1):
                assert a not in seen
                seen.add(a); a=(M*a-C)%p
                if a==0: break
            assert a==0
            counts['affine_cycles']+=1
for i in range(101):
    p=1+30*(1<<i)
    assert p%15==1 and (p+1)%15==2
    assert (p%31==0)==(i%5==0)
    assert F(p,1<<i)==30+F(1,1<<i)
    counts['finite_screen_rows']+=1
    counts['repeated_31']+=(p%31==0)
# A genuine complete odd tree of the known a=6 source: 65=5*13, 13->7->none.
# Synthetic composite but coprime chain: 7 (leaf), 27=4*7-1 (not coprime to 5? yes),
# 107=4*27-1. Also pairwise coprime. Verify maximal-label denominator for all subsets.
for labels in [(7,13),(7,27,107),(31,61,121)]:
    assert all(gcd(p,10)==1 for p in labels)
    assert all(gcd(a,b)==1 for a,b in combinations(labels,2))
    for k in range(1,len(labels)+1):
        for ss in combinations(labels,k):
            y=F(1)
            for p in ss: y*=F(p+1,p)
            r=next(iter(factorint(max(ss))))
            assert y.denominator%r==0
            counts['core_subset_controls']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
