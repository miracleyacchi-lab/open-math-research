#!/usr/bin/env python3
"""All-size parent exclusions using simultaneous artificial-root path cuts."""
import cap_color as C
import check as K
from fractions import Fraction as F
from math import prod
from itertools import product

C.B=1000000; C.G=C.closures(); G=C.G
assert len(G)==7399
base=(3,313)
base_labels=G[3][1]|G[313][1]
mandatory_edges={q:p for r in K.COMP for p in K.COMP[r] for q in G[p][0]}
mandatory_edges[199]=397

def compatible(p):
    t=G[p][1]
    if t&base_labels:return False
    # Every proper descendant q with a known direct parent must contain
    # that parent in the subtree. The top p may itself have a parent outside.
    return all(q==p or q not in t or parent in t
               for q,parent in mandatory_edges.items())

def cap(roots):
    rs=base+tuple(roots)
    used=set()
    for p in rs:
        assert not used&G[p][1]
        used|=G[p][1]
    return C.H2*C.H5*C.forest_cap(rs)

def parent_min(r):
    # Overestimate tail using every eligible parent; if none are <=B,
    # any actual parent must be >=B+1. A true root has empty tail.
    return min([C.B+1]+[p for p,(ch,t) in G.items() if r in ch and not t&base_labels])

def tail(r):
    k=parent_min(r)
    return F(k+1,k-1)

def candidates(r,c):
    assert c<2
    b=(2+c)/(2-c);assert b<C.B
    raw=[p for p,(ch,t) in G.items() if p<=b and r in ch and not t&base_labels]
    good=[p for p in raw if compatible(p)]
    print('parent',r,'cap',float(c),'bound',int(b),'raw',raw,'compatible',good,flush=True)
    return good

# 61 has one of 3 possible parents. If the cap with an artificial
# fixed root is below 2, an upward continuation is mandatory.
assert candidates(61,cap([61]))==[487,1951,3049]
# 3049 branch forces a unique series of higher ancestors.
for p,q in [(3049,24391),(24391,48781),(48781,97561)]:
    assert candidates(p,cap([p]))==[q]
# Simultaneously cut above the two disjoint fixed subtree roots,
# bounding the tail above the first by the least possible parent.
# 97561 forces an impossible supplier for 397.
assert candidates(397,cap([97561,397])*tail(97561))==[]
print('3049 branch excluded',flush=True)

# 1951 branch: five further forced parents, pairwise disjoint closures.
for r,q in [(103,823),(73,1459),(127,2539),(397,12703),(499,997)]:
    assert candidates(r,cap([1951,r])*tail(1951))==[q]
rs=[1951,823,1459,2539,12703,997]
for r,q in [(997,1993),(1459,2917),(2539,5077)]:
    c=cap(rs)*prod(tail(s) for s in rs if s!=r)
    assert candidates(r,c)==[q]
    rs=[s if s!=r else q for s in rs]
c=cap(rs)*prod(tail(s) for s in rs)
print('1951 final roots',rs,'universal cap including every tail',float(c),flush=True)
assert c<2
print('1951 branch excluded; 61 parent is 487',flush=True)
# Once an edge q->child is known, an eligible subtree containing that
# child as proper descendant must contain its unique known parent.
# Filter by this necessary condition, keeping the unfiltered table G
# for the underlying exact identities.
mandatory_edges[61]=487
C.G={p:(ch,t) for p,(ch,t) in G.items() if all(q==p or q not in t or pa in t
                                             for q,pa in mandatory_edges.items())}
assert len(C.G)==1072
c=cap([499]); assert c<2
b=(2+c)/(2-c); assert b<C.B
parents=[p for p,(ch,t) in C.G.items() if p<=b and 499 in ch and not t&base_labels]
assert parents==[997]
print('parent 499 constrained cap',float(c),'bound',int(b),'unique parent',parents,flush=True)

# Strengthened all-size color bands now using mandatory 487 and 397.
C.B=100000;C.G=C.closures()
K.COMP.pop(61);K.COMP[487]=(487,61,31)
K.COMP.pop(199);K.COMP[397]=(397,199)
K.COMP.pop(499);K.COMP[997]=(997,499)
K.FREE=(103,73,487,127,397,997)
C.FREE=K.FREE
C.LEAF={r:next(p for p in K.COMP[r] if not C.G[p][0]) for r in K.COMP}
bands={}
for bits in product((0,1),repeat=6):
    f=tuple(p for p,b in zip(K.FREE,bits) if b)
    bands[f]=C.merge(C.band(f,False))
merged=C.merge([i for b in bands.values() for i in b])
print('bands',[(float(l),float(h)) for l,h in merged],flush=True)
dens=F(100,69)*sum((h-l)/l for l,h in merged)
assert dens<F(285,1000)
print('density bound',float(dens),flush=True)
possible_small=[]
for X in range(1,101):
    Y=(5**X).bit_length()-1;R=F(5**X,2**Y)
    possible=[(f,H) for f,H in K.ownership(X)
              if any(l<=R<=h for l,h in bands[f])]
    if possible:print('X',X,possible,flush=True)
    if possible and X<=13:possible_small.append((X,possible))
assert possible_small==[(3,[((),0)])]
print('X<=13 excluded without extension enumeration (X=3 forces e=4).',flush=True)
