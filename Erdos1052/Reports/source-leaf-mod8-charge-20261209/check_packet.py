#!/usr/bin/env python3
"""Finite exact packet/valuation checks for FERMAT_PACKET_LEAVES.md; not proof of H2."""
import json
from math import isqrt, prod


def factor(n):
    fac = {}
    q = 2
    while q*q <= n:
        while n%q==0:
            fac[q] = fac.get(q,0)+1
            n//=q
        q=3 if q==2 else q+2
    if n>1:fac[n]=1
    return fac


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def tau(n):
    return prod(e+1 for e in factor(n).values())


def omega(n):
    return sum(factor(n).values())


def odd_plus_packets(x,u):
    q={}
    for d in range(1,u+1,2):
        if u%d:continue
        value=x**d+1
        for f in q:
            if d%f==0:
                assert value%q[f]==0
                value//=q[f]
        assert value>1
        q[d]=value
    assert prod(q.values())==x**u+1
    return q


counts={'fermat_mod3_mod5_mod8':0,'five_packets':0,'cyclotomic_decompositions':0,'tau_omega':0}
for k in range(2,8):
    b=1<<k
    assert (2**b+1)%5==2
    q=(2**(b-1)+1)//3
    assert 3*q==2**(b-1)+1
    assert q%8==3 and q%5==3
    if k%2==0:
        assert (2**b+2)%9==0
    counts['fermat_mod3_mod5_mod8']+=1

for s in (1,2):
    x=5**(1<<s)
    for u in (1,3,5,7):
        if (1<<s)*u>12:continue
        F=odd_plus_packets(x,u)
        assert F[1]//2 in (13,313)
        assert F[1]%2==0 and all(v%2 for d,v in F.items() if d>1)
        counts['five_packets']+=1

for k in (2,3,4):
    x=2**(1<<k)
    for u in (1,3,5):
        if (1<<k)*u>32:continue
        F=odd_plus_packets(x,u)
        assert len(F)==tau(u)
        counts['cyclotomic_decompositions']+=1

for u in range(1,251,2):
    for v in range(1,101,2):
        assert tau(u)+tau(v)+2>=omega(u)+omega(v)+4
        counts['tau_omega']+=1

print(json.dumps({'status':'PASS','counts':counts,
 'scope':'finite exact packet and congruence controls, not an actual H2 instance'},indent=2))
