"""Independent exact controls: cyclotomic Mobius products, signed transport,
zero-charge residue obstructions, and at-most-one dyadic T=2 exception.
Finite checks, not proof of the universal theorem.
"""
from itertools import product
from fractions import Fraction
from math import prod
import json

def factor(n):
    r={};q=3
    while q*q<=n:
        while n%q==0:r[q]=r.get(q,0)+1;n//=q
        q+=2
    if n>1:r[n]=r.get(n,0)+1
    return r

def mobius(n):
    f=factor(n)
    return 0 if any(e>1 for e in f.values()) else (-1)**len(f)

def phi(base, exp, d):
    r=Fraction(1)
    for k in range(1,d+1,2):
        if d%k==0:
            m=mobius(d//k)
            if m==1:r*=base**(exp*k)+1
            elif m==-1:r/=base**(exp*k)+1
    assert r.denominator==1
    return r.numerator

c=dict(partitions=0,group_equations=0,signed_transports=0,signed_ratios=0,forbidden_residue_windows=0,exception_product=0,leaf_tails=0)
for u in range(1,151,2):
    f=factor(u);qs=list(f);ds=[d for d in range(1,u+1,2) if u%d==0]
    for cut in ds:
        r=factor(cut);buckets={}
        for d in ds:
            v=factor(d);key=tuple(0 if v.get(q,0)<=r.get(q,0) else v[q] for q in qs)
            buckets.setdefault(key,[]).append(d)
        assert len(buckets)==prod(f[q]-r.get(q,0)+1 for q in qs)
        assert sum(map(len,buckets.values()))==len(ds)
        for key,group in buckets.items():
            A=prod(q**(r.get(q,0) if i==0 else i-1) for q,i in zip(qs,key));R=prod(q for q,i in zip(qs,key) if i)
            assert A%cut==0
            for base in (2,5):
                assert prod(phi(base,1,d) for d in group)==phi(base,A,R)
                c['group_equations']+=1
        c['partitions']+=1

def signed(s,eps):return 2**s+eps*2**((s+1)//2)+1
for s in range(5,52,2):
    for q in range(3,52,2):
        sign=1 if q%8 in (1,7) else -1
        for eps in (-1,1):
            A=signed(s,eps);B=signed(s*q,eps*sign)
            assert B%A==0
            c['signed_transports']+=1
            F=Fraction(B//A,2**((q-1)*s))
            assert F> (1 if eps==-1 else Fraction(1,2))
            c['signed_ratios']+=1
# m=b*q^j: q=3 separately covered by the tripling theorem. Check each
# two consecutive layers with m>=7 and k>=2, irrespective of exponent size.
for k in range(2,21):
    for q in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61):
        def forbidden(j):
            m=2**k*q**j
            return m%3==2 or m%5==4 or m%10==6
        for j in range(12):
            if 2**k*q**j>=7:
                assert forbidden(j) or forbidden(j+1)
                c['forbidden_residue_windows']+=1
for m in range(7,1001):
    assert Fraction(2,1+Fraction(2,2**m))**2>2
    c['exception_product']+=1
for m in range(4,1001):
    n=2*m;g=Fraction(16,2**m)
    # Compute the high-leaf tail exactly (sum over w for h<=n, plus h>n).
    # Only 40 sample n need large exact w enumeration; rest use integer bound.
    if m<=40:
        S=Fraction(5,2*2**n)
        for h in range(1,n+1):
            A=2**h
            while A<=2**n:A*=5
            S+=Fraction(5,2*A)
        assert S<=Fraction(5*(n+1),2*2**n)
        assert S/(1-S)<g/2
    assert 5*(n+1)<2**(m+3)
    c['leaf_tails']+=1
print(json.dumps(c,sort_keys=True,indent=2))
