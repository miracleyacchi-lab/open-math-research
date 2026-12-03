#!/usr/bin/env python3
"""First-layer isometry and sharper residual classes for large q.
Universal isometry proved by factorization and LTE in README; these
integer tests are regression, not extrapolation to all f or q.
"""
from math import gcd
import json
from random import Random

def val(n):
    assert n
    v=0
    while n%5==0:n//=5;v+=1
    return v

def charged(f,h):
    # Reduce exponent by full period, then divide by 5 exactly.
    M=5**h;P=8*M
    f=f%P
    assert f%2
    chi=1 if f%8 in (1,7) else -1
    z=(pow(2,f,5*M)+chi*pow(2,(f+1)//2,5*M)+1)%(5*M)
    assert z%5==0
    return z//5

rng=Random(1052); controls=0;special=0
for h in range(7):
    for r in (1,3,5,7):
        for i in range(100):
            f=r+8*rng.randrange(1,10**8)
            k=rng.randrange(1,1000)
            while k%5==0:k+=1
            g=f+8*5**h*k
            assert val(f-g)==h
            assert (charged(f,h+1)-charged(g,h+1))%5**h==0
            assert (charged(f,h+1)-charged(g,h+1))%5**(h+1)!=0
            controls+=1
            if r==3:
                q=3+8*5**h*k
                assert val(q-3)==h
                assert (charged(q,h+1)-1)%5**h==0
                assert (charged(q,h+1)-1)%5**(h+1)!=0
                special+=1
# Direct permutation certificate for every residue in fixed mod8, up to 5^4.
permutation=0
for h in range(1,5):
    M=5**h
    for r in (1,3,5,7):
        vals={charged(r+8*k,h) for k in range(M)}
        assert vals==set(range(M));permutation+=M
# Exact residual classes for absence of a small-charge witness.
# For nonfavorable q, first layer charged quotient is C_q/5.
res=[]
for h in (2,3,4):
    M=5**h;P=8*M
    exc=[]
    for q in range(1,P):
        if q%40 not in (3,9,27):continue
        if charged(q,h) in (1,M-1):exc.append(q)
    res.append(dict(h=h,period=P,exception_residues=exc))
assert res[-1]['exception_residues']==[3,67,3649]
# Direct exact division check for first layers with q=3 mod40.
exact=0
for q in range(43,5000,40):
    C=2**q-2**((q+1)//2)+1
    assert C%5==0
    assert val(C//5-1)==val(q-3)
    exact+=1
# Check the small-child inequality using least modular inverse, with all
# q (including composites) satisfying the congruence hypothesis.
child=0
for q in range(43,20001,40):
    if q%3==0:continue
    for w in range(2,val(q-3)+1,2):
        N=6*q;J=pow(5**w,-1,N)
        assert J%6==1 and J>=1
        assert 25*J>8*q
        child+=1
print(json.dumps(dict(isometry_controls=controls,special_controls=special,permutation_controls=permutation,first_layer_residues=res,exact_special_controls=exact,least_child_controls=child),sort_keys=True,indent=2))
