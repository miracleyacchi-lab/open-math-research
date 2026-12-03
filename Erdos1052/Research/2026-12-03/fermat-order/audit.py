#!/usr/bin/env python3
"""Exact arithmetic controls, not a search for genuine unitary-perfect solutions."""
from math import isqrt, prod, gcd
from collections import Counter
import json

R=(3,5,17,257,65537,641)

def isprime(n):
    return n>=2 and (n==2 or (n%2 and all(n%d for d in range(3,isqrt(n)+1,2))))

def prime_factors(n):
    out=[]
    for p in range(2,isqrt(n)+1):
        if p*p>n: break
        if n%p==0:
            out.append(p)
            while n%p==0: n//=p
    if n>1: out.append(n)
    return out

def order(a,r):
    assert gcd(a,r)==1
    h=r-1
    for p in prime_factors(h):
        while h%p==0 and pow(a,h//p,r)==1: h//=p
    assert pow(a,h,r)==1 and all(pow(a,h//p,r)!=1 for p in prime_factors(h))
    return h

def v2(n): return (n&-n).bit_length()-1

c=Counter()
for s,r in enumerate(R):
    assert isprime(r) and (s==0 or r%3==2)
    assert pow(2,2**s,r)==r-1 and order(2,r)==2**(s+1)
    c['fermat_moduli']+=1
assert len(set(R))==len(R)
M=prod(R[:5]); assert M==2**32-1
assert max(r-1 for r in R)==65536
roots=[i for i in range(1,641) if pow(i,5,641)==1]
ls=sorted((i-1)*pow(2*M,-1,641)%641 for i in roots)
assert roots==[1,357,472,531,562] and ls==[0,20,188,363,552]
assert 1+2*M*min(i for i in ls if i)>1
qmin=1+2*M*min(i for i in ls if i)
assert qmin==171798691801
assert sum(v2(r-1) for r in R)==38
for j in range(641):
    assert (pow(1+2*M*j,5,641)==1)==(j in ls)
    c['crt_class_checks']+=1

Q=[q for q in range(3,502,2) if isprime(q)]
# For every chosen t-class and each small prime q, check positive-multiple hits.
for k,r in enumerate(R):
    for t in [2**k*o for o in (1,3,5,17) if 2**k*o>=2]:
        assert v2(t)==k and pow(2,t,r)==r-1
        for q in Q:
            if q==r:
                if q==3: continue  # separate q=3 one-leaf proof, not assumed here
                for j in (1,3,5,7,9):
                    assert (pow(2,t,3)*pow(q,j,3)+1)%3==0 and 2**t*q**j+1>3
                    c['equal_modulus_odd_hits']+=1
                continue
            h=order(q,r)
            for l in (1,2,5):
                j=l*h
                assert (pow(2,t,r)*pow(q,j,r)+1)%r==0
                # r divides 2^t+1; since j>=1, proper divisibility is automatic.
                assert 2**t+1>=r and q>1 and j>0
                c['positive_multiple_hits']+=1
# Test odd-order obstruction, with t divisible by all explicit periods.
for r in R:
    for q in Q:
        if q==r: continue
        h=order(q,r)
        odd=(r-1)>>v2(r-1)
        assert (h%2==1)==(pow(q,odd,r)==1)
        c['odd_order_equivalence']+=1
        if h%2==0:
            for t in (64,128,192):
                for l in (0,1,3):
                    j=h//2+l*h
                    assert (pow(2,t,r)*pow(q,j,r)+1)%r==0 and 2**t>r
                    c['half_order_hits']+=1
# q+-2 criterion: select a prime factor satisfying the appropriate symbol.
for q in Q:
    if q%8==1: continue
    n=q+2 if q%8 in (3,5) else q-2
    target=-2 if q%8 in (3,5) else 2
    r=next(p for p in prime_factors(n) if pow(target%p,(p-1)//2,p)==p-1)
    h=order(q,r)
    assert r!=q and r<=q+2 and h%2==0
    assert q%r==target%r and pow(2,h,r)==1
    c['q_plusminus2_certificates']+=1
    table={pow(q,j,r):j for j in range(h)}
    for t in range(2,19):
        j0=table[(-pow(pow(2,t,r),-1,r))%r]
        j=j0 or h
        assert (pow(2,t,r)*pow(q,j,r)+1)%r==0
        assert 2**t*q+1>r
        c['q_plusminus2_hits']+=1
# Finite counting controls independent of any forest existence.
for h in range(1,31):
    for m in range(1,151):
        n=sum(j%h==0 for j in range(1,m))
        assert n==(m-1)//h and m<=(n+1)*h
        c['multiple_count_checks']+=1
        for j0 in range(1,h+1):
            n2=sum(j>=j0 and (j-j0)%h==0 for j in range(m))
            assert m<=j0+n2*h
            c['shifted_count_checks']+=1
print(json.dumps({'counts':dict(sorted(c.items())), 'moduli':R, 'L':65536, 'M':M, 'qmin':qmin, 'roots_mod_641':roots, 'l_residues':ls,'unit_density':'1/2^38','scope':'exact arithmetic regression; not actual H2 solutions'},sort_keys=True,indent=2))
