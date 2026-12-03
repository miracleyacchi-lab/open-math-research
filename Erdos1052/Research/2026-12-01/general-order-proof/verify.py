#!/usr/bin/env python3
"""Independent integer certificate checker; stdlib only.

Checks exact multiplicative orders, prime labels by full trial division,
and every explicitly alleged forbidden supply path. This establishes
infinite congruence classes when paired with the theorem in README.md.
It does NOT prove the original open Erdos1052 H2.
"""
from pathlib import Path
import json
import math

ROOT = Path(__file__).resolve().parent
DIRECT = json.loads((ROOT / 'certificates.json').read_text())['samples']
DEEP = json.loads((ROOT / 'complete_valuation_certificates.json').read_text())['cases']

# Full trial division, not a probable-prime test.
max_label = max(max([x['q']] + ([x['r']] if x['r'] is not None else [])) for x in DIRECT)
max_label = max(max_label, max(max(path) for x in DEEP for path in x['paths']))
limit = math.isqrt(max_label)
sieve = bytearray(b'\1') * (limit+1)
sieve[0:2] = b'\0\0'
for p in range(2, math.isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p] = b'\0' * (((limit-p*p)//p)+1)
primes = [p for p, v in enumerate(sieve) if v]

def is_prime(n):
    if n<2:return False
    return all(n%p for p in primes if p*p<=n)

def prime_order(x):
    kind,v,w,t=x['case'],x['v'],x['w'],x['t']
    n= (2**(v+1)*3**(w+1)*t) if kind=='even' else 3**(w+1)*t
    q=x['q']
    assert n==x['order'] and is_prime(t) if t!=1 else n==x['order']
    assert is_prime(q),('nonprime source',q)
    assert q>5 and q%n==1,(q,n)
    assert pow(2,n,q)==1,(q,'order not dividing n')
    for r in set([3,t,2 if kind=='even' else 3]):
        if r>1:
            assert n%r==0 and pow(2,n//r,q)!=1,(q,n,r,'smaller order')
    # Representative in the correct residue class; this is only a sanity
    # check. Universality is proved by the order formula, not samples.
    if kind=='even':
        k=2**v*3**w*t
        z=pow(2,k,q)
        assert (z*z-z+1)%q==0,(q,'Phi6 failed')
    else:
        m=3**w*t
        if m%4!=1:m*=7
        assert m%4==1 and m%2==1
        z=pow(2,m,q)
        assert (z*z+z+1)%q==0,(q,'Phi3 failed')
    return n

for x in DIRECT:
    n=prime_order(x)
    q=x['q'];r=x['r'];kind=x['obstruction']
    if kind=='bad':
        assert is_prime(r) and r not in (2,5) and r%3==2 and (q+1)%r==0, x
    elif kind=='square':
        assert is_prime(r) and r not in (2,5) and (q+1)%(r*r)==0,x
    elif kind=='parity':
        assert x['case']=='even'
        val5=0;y=q+1
        while y%5==0:
            val5+=1;y//=5
        assert val5%2==1,x
    else:raise ValueError(x)

for x in DEEP:
    prime_order(x)
    path_list=x['paths'];kind=x['obstruction']
    if kind in ('bad','square'):
        assert len(path_list)==1,x
        path=path_list[0]
        assert len(path)>=2 and path[0]==x['q'],x
        for a,b in zip(path[:-1],path[1:]):
            assert is_prime(a) and b not in (2,5) and (a+1)%b==0,x
        r=path[-1]
        assert is_prime(r) and r not in (2,5),x
        if kind=='bad':assert r%3==2,x
        else:assert (path[-2]+1)%(r*r)==0,x
    elif kind=='collision':
        assert len(path_list)==2,x
        for path in path_list:
            assert path[0]==x['q']
            for a,b in zip(path[:-1],path[1:]):
                assert is_prime(a) and is_prime(b) and (a+1)%b==0,x
        assert path_list[0][-1]==path_list[1][-1],x
        assert path_list[0][-2]!=path_list[1][-2],x
    else:raise ValueError(x)

assert len(DIRECT)==137
assert len(DEEP)==19
assert len({(x['case'],x['v'],x['w'],x['t']) for x in DIRECT})==137
assert len({(x['case'],x['v'],x['w']) for x in DEEP})==19
assert all(x['t']==1 for x in DEEP)
print('EXACT_ORDER_AND_SUPPLY_CERTIFICATES_ACCEPTED')
print('prime-by-trial bound:',limit)
print('conditional cofactor obstructions:',len(DIRECT))
print('new base-valuation obstructions:',len(DEEP))
