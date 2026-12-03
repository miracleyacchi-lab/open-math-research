#!/usr/bin/env python3
"""Independent CRT, residue density, and modular-orbit controls."""
import json
from math import isqrt, prod
from collections import Counter

R=[3,5,17,257,65537,641]
C=Counter()
for s,r in enumerate(R):
    assert all(r%d for d in range(2,isqrt(r)+1))
    z=1
    for h in range(1,r):
        z=z*2%r
        if z==1: break
    assert h==2**(s+1) and (2**(2**s)+1)%r==0
    C['modulus_orders']+=1
    odd=r-1
    while odd%2==0: odd//=2
    allowed=[a for a in range(1,r) if pow(a,odd,r)==1]
    assert len(allowed)==odd
    C['unit_residues']+=r-1
    if s<5: assert allowed==[1]
    else: assert allowed==[1,357,472,531,562]
M=prod(R[:5]); assert M==4294967295
valid=[]
# Direct progression over the entire CRT period, including the smallest positive representative.
for l in range(1,642):
    n=1+2*M*l
    assert n%2==1 and all(n%r==1 for r in R[:5])
    x=n%641
    if pow(x,5,641)==1: valid.append(l)
    C['crt_progression']+=1
assert valid==[20,188,363,552,641]
assert 1+2*M*valid[0]==171798691801
assert prod(r-1 for r in R)//5==2**38
# Independent direct orbits for small moduli; verify the multiplicity bound from explicit hit lists.
for r in [3,5,17,257,641]:
    for q in range(3,80,2):
        if not all(q%d for d in range(2,isqrt(q)+1)) or q==r: continue
        orbit=[1]; x=q%r
        while x!=1:
            orbit.append(x); x=x*q%r
        h=len(orbit)
        assert len(set(orbit))==h
        for t in (2,3,4,8,16,32,64,96,128):
            target=(-pow(2,-t,r))%r
            if target not in orbit: continue
            j0=orbit.index(target)
            for budget in (0,1,2,4):
                # (budget+1) proper hits at positive indices force m below last+1.
                first=j0 if j0>0 else h
                last=first+budget*h
                hits=[j for j in range(1,last+1) if orbit[j%h]==target]
                assert len(hits)==budget+1 and last<=(budget+1)*h
                # Check modular identity, not whether a genuine forest exists.
                assert all((pow(2,t,r)*pow(q,j,r)+1)%r==0 for j in hits)
                C['explicit_hit_budgets']+=1
print(json.dumps({'counts':dict(sorted(C.items())), 'minimum_positive_l':valid[0], 'valid_l':valid,'qmin':171798691801,'density_denominator':2**38},sort_keys=True,indent=2))
