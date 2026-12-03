#!/usr/bin/env python3
"""Independent exact verification of the logarithmic-band audit.
Re-evaluate the low-order subsets via modular powers, and compare the
cap intervals with a different certified integer comparison.
"""
import json
from itertools import combinations
from math import comb, prod, isqrt

A=1<<44

def bits(n): return n.bit_length()

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def dyadic_cap_compare(j,offset,b,C,k):
    """Return (2^j-offset)^b > C^b * 2^k, exactly.
    Use 1 - b*x <= (1-x)^b <= 1, then exact fallback.
    All comparisons are between integers, no floating point.
    """
    v=(1<<j)-offset
    if v<=0:return False
    exp=b*j-k
    if exp<0:return False
    gap=(1<<exp)-C**b
    if gap<=0:return False
    z=(b-1)*j-k
    if z>=0:
        if gap>(b*offset<<z):return True
    elif (gap<<(-z))>b*offset:return True
    return v**b>(C**b<<k)

with open('audit.json') as f:data=json.load(f)
assert data['chebyshev_controls']==9999
prime_product=1
for T in range(2,10001):
    if prime(T):prime_product*=T
    assert prime_product.bit_length()<=4*T

unions=0;low=0
for row in data['order_union_cases']:
    D,T,t,qs=(row[x] for x in ('D','T','t','qs'))
    assert all(prime(q) and q not in (2,3,5) and q>T and (1<<D)<=q<(1<<(2*D)) for q in qs)
    total=0;small=0
    for group in combinations(qs,t):
        d=prod(group);total+=1
        if any(pow(beta,i,d)==1 for beta in (2,5) for i in range(1,T)):small+=1
    assert total==row['total'] and small==row['small'] and total-small==row['forced']
    v=(3*T)//D
    assert small<=2*T*(comb(v,t) if v>=t else 0)
    unions+=total;low+=small
assert unions==data['union_subset_controls'] and low==data['low_order_subsets']

intervals=0;endpoints=0
for row in data['caps']:
    c,H,p,b,lam,mode=(row[k] for k in ('c','H','p','b','lam','mode'))
    z=p+lam
    # Recompute from the stated proof constants, independently of audit.py.
    t0=50+bits(c+1)
    Tc=t0+1
    C1=H if mode=='multiplicity' else 2*H+8*c
    extra=0 if mode=='multiplicity' else 94+2*bits(c+3)
    jmin=1 if mode=='multiplicity' else 45
    B=2*(96*A*Tc*C1+extra)
    j=max(jmin,(2*b+b-z-1)//(b-z))
    while (1<<((b-z)*j))<=(B*(j+1))**b:j+=1
    assert j==row['j0'] and B==row['B'] and jmin==row['jmin']
    # Once above 2/(1-theta-lambda), the comparison ratio is increasing.
    assert j*(b-z)>=2*b
    for k in range(j,j+20):
        assert (1<<((b-z)*k))>(B*(k+1))**b
        endpoints+=1
    last=jmin-1;excluded=0
    for k in range(jmin,j):
        m=k+1;t=t0+m
        off=0 if mode=='multiplicity' else 2*(45+bits(c+3)+2*m)
        if dyadic_cap_compare(k,1+off,b,96*A*t*C1,z*m):excluded+=1
        else:last=k
        intervals+=1
    assert excluded==row['excluded_intervals'] and last+1==row['refined']
assert intervals==data['cap_intervals'] and endpoints==data['cap_endpoint_controls']
print(json.dumps(dict(caps=len(data['caps']),intervals=intervals,endpoints=endpoints,union_cases=len(data['order_union_cases']),subsets=unions,low_order_subsets=low,prime_product_controls=9999),sort_keys=True,indent=2))
