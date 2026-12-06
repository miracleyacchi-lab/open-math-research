#!/usr/bin/env python3
"""Exact rational model of conditioned subcubes; no source claims."""
import math, random, json
from collections import Counter
from fractions import Fraction
rng=random.Random(2026120623)
c=Counter()
for trial in range(100):
    t=7**30*11**(trial%5)
    ds=[101,103,107,109,113,127,131,137]+[2**(400+trial),3**(300+trial)]
    rng.shuffle(ds)
    assert all(math.gcd(t,d)==1 for d in ds)
    assert all(math.gcd(a,b)==1 for i,a in enumerate(ds) for b in ds[i+1:])
    fs=[Fraction(d+1,d) for d in ds];assert math.prod(fs)<2
    r=len(fs);N=1<<r;vals=[1]*N
    for S in range(1,N):
        i=(S&-S).bit_length()-1
        vals[S]=vals[S^(1<<i)]*(ds[i]+1)*pow(ds[i],-1,t)%t
    target=rng.choice(vals)
    if math.gcd(target,t)>1:target=1
    gs=[math.gcd(t,v-target) for v in vals]
    def cap(J,h):
        T=math.prod(ds[i] for i in J);L=1
        while t**L<T:L+=1
        K=(2*h-1)*h*h*L;m=len(J)
        return sum(sorted([math.comb(m,i) for i in range(m+1)],reverse=True)[:K])
    order=sorted(range(r),key=lambda i:ds[i])
    for h in (1,2,3):
        n_hi=sum(g**h>=t for g in gs)
        full=cap(order,h)
        for m in range(1,r+1):
            J=order[:m];mask=sum(1<<i for i in J);cc=cap(J,h)
            bins=Counter(S&~mask for S,g in enumerate(gs) if g**h>=t)
            assert all(v<=cc for v in bins.values())
            bound=cc*(1<<(r-m));assert n_hi<=bound
            c['fiber_bounds']+=1;c['fibers']+=1<<(r-m)
            if bound<full:c['strict_improvements']+=1
            if h==1 and m==8:
                assert bound<full and n_hi>=1
                c['explicit_nontrivial_examples']+=1
print(json.dumps({'status':'PASS','counts':dict(sorted(c.items())),'scope':'synthetic rational blocks, not H2 witnesses'},indent=2))
