#!/usr/bin/env python3
"""Exact arithmetic controls for packetwise denominator-escape deductions.
No full H2 witness, not an all-size proof and not a Lean/kernel verification.
The packet-order tests concern local source factorizations, not unitary-perfect E examples.
"""
from math import gcd, isqrt
from collections import Counter
import json


def divs(n):
    return [d for d in range(1, n+1) if n%d==0]


def factors(n):
    fs={}; p=2
    while p*p<=n:
        while n%p==0:
            fs[p]=fs.get(p,0)+1; n//=p
        p=3 if p==2 else p+2
    if n>1:fs[n]=fs.get(n,0)+1
    return fs


def phi(n):
    a=n
    for p in factors(n):a=a//p*(p-1)
    return a


def packets(k,u):
    assert k>=2 and u%2==1
    b=1<<k; X=1<<b
    out={}
    for d in divs(u):
        prod=1
        for f in divs(d):
            if f<d:prod*=out[f]
        assert (X**d+1)%prod==0
        out[d]=(X**d+1)//prod
        assert out[d]> (X-1)**phi(d)
        assert out[d]%3 == (2 if d==1 else 1)
        assert out[d]%5 == (2 if d==1 else 1)
    assert sum(phi(d) for d in out)==u
    val=1
    for q in out.values():val*=q
    assert val==X**u+1
    return out


def order2(p,divides):
    assert pow(2,divides,p)==1
    order=divides
    for l in factors(order):
        while order%l==0 and pow(2,order//l,p)==1:
            order//=l
    assert pow(2,order,p)==1
    return order


cnt=Counter()
for k in (2,3,4):
    for u in (1,3,5,9,15,21):
        pkts=packets(k,u)
        cnt['integer_packet_products']+=1
        cnt['degree_and_modular_packet_tests']+=len(pkts)

# Selected manageable exact factorizations, checked by complete trial division.
# The source is NOT claimed to satisfy the full unitary perfect equation.
checked=[]
for k,d in ((2,1),(2,3),(3,1),(3,3),(3,5),(4,1),(4,3)):
    b=1<<k
    q=packets(k,d)[d]
    assert q.bit_length()<=33
    f=factors(q)
    assert all(m==1 for m in f.values())
    for p in f:
        m=order2(p,2*b*d)
        assert m==2*b*d
        assert (p-1)%(4*b*d)==0
        cnt['exact_prime_orders']+=1
    checked.append({'k':k,'d':d,'packet':str(q),'roots':[int(p) for p in f]})

# Compare the actual k-filter literals, not inferred or rounded ranges.
excluded={2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
          21,22,23,25,26,27,28,29,30,31,32}
allow=[k for k in range(2,40) if k not in excluded]
assert allow==[20,24,33,34,35,36,37,38,39]

# Explicit local modular-3 supplier collision control, OUTSIDE E.
q7=packets(3,7)[7]
assert q7%(3)==1
assert q7%5153==0 and q7%54410972897==0
assert 5153%3==54410972897%3==2
cnt['verified_supplier_collision_example']+=1

# Test a direct five charge 2 at a 3-free root congruent 1 mod32.
p,q=15649,313
assert p%32==1 and p%3==1 and q%3==1
assert p+1==2*25*q and (q+1)==2*157
cnt['mod3_even_five_charge_example']+=1

result={'status':'PASS','counts':dict(cnt),'checked_prime_packets':checked,
        'high_dyadic_k_allowed_by_H2_exact_filter':allow,
        'scope':'small cyclotomic packet integer controls, not valid E/H2 cases; the full root/denominator theorem is paper-level',
        'new_Lean_proof':False,'official_H2_submitted':False}
print(json.dumps(result,indent=2,sort_keys=True))
