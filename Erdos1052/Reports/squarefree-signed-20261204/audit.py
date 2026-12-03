#!/usr/bin/env python3
"""Exact finite residue certificate for all odd-even pairs of binary layers.
The finite check is of a proved periodic reduction, not a bound on q or j.
"""
from math import gcd, prod, isqrt
from fractions import Fraction as F
import json

M=125
P=8*M
assert pow(2,P//2,5*M)==1 and pow(4,P,5*M)==1

def chi(f): return 1 if f%8 in (1,7) else -1

def N(f,m): return (pow(2,f,m)-chi(f)*pow(2,(f+1)//2,m)+1)%m

def norm(f,m):
    z=pow(4,f,5*m)+1
    assert z%5==0
    return (z//5)%m

# Charged signed quotient, computed via full quotient and nonfive quotient.
def signed(q,x):
    d=q*x%P
    assert gcd(x,P)==gcd(d,P)==1
    return norm(d,M)*pow(norm(x,M),-1,M)*N(x,M)*pow(N(d,M),-1,M)%M

rows=[]
for q in range(1,P):
    if q%40 not in (3,9,27): continue
    assert gcd(q,P)==1
    x=1; orbit=[]
    while True:
        c1=signed(q,x); c2=signed(q,q*x%P)
        assert c1 not in (1,M-1) or c2 not in (1,M-1)
        orbit.append((x,c1,c2))
        x=x*q*q%P
        if x==1: break
        assert len(orbit)<=P
    rows.append(dict(q=q,period_pairs=len(orbit),bad_odd=sum(a in (1,M-1) for _,a,b in orbit),bad_even=sum(b in (1,M-1) for _,a,b in orbit),first_pair=list(orbit[0][1:]),orbit=orbit))
assert len(rows)==75

# Separate exact squarefree Mobius check, including d with 3.
def factors(n):
    out=[];p=2
    while p*p<=n:
        while n%p==0:out.append(p);n//=p
        p+=1
    if n>1:out.append(n)
    return out
sf=[]
for d in range(3,2002,2):
    if d%5==0:continue
    ps=factors(d)
    if len(ps)!=len(set(ps)):continue
    b=F(1);c=F(1)
    for mask in range(1<<len(ps)):
        f=d//prod(q for i,q in enumerate(ps) if mask>>i&1)
        sg=(-1)**mask.bit_count()
        v=2**((f+1)//2)*chi(f)
        b*=F(2**f-v+1)**sg;c*=F(2**f+v+1)**sg
    assert b.denominator==c.denominator==1
    expect=(5,1) if d%3==0 else (1,5)
    assert (b.numerator%8,c.numerator%8)==expect
    sf.append(d)

# Exact integer exponent comparison for arbitrary multiplicities (finite
# regression; universal proof is elementary pairing and sum of odd indices).
weights=[]
for m in range(1,1001):
    t=m*(m+1)//2;k=m//2
    assert sum(range(1,2*k,2))==k*k
    assert t+k*k>=2*m or m==1
    weights.append(t+k*k)

# Primorial bounds for the restricted child primes.
def prime(n): return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def primorial_cap(K):
    n=0;p=7;v=1
    while True:
        if prime(p):
            if v*p>K:return dict(K=K,n=n,r=(n+1).bit_length()-1,product=v,next_prime=p)
            v*=p;n+=1
        p+=12
examples=[primorial_cap(10**k) for k in (6,8,12,20,50,100)]
print(json.dumps(dict(modulus=M,period=P,residue_classes=len(rows),pair_states=sum(r['period_pairs'] for r in rows),bad_odd_states=sum(r['bad_odd'] for r in rows),bad_even_states=sum(r['bad_even'] for r in rows),first_layer_exception_residues=[r['q'] for r in rows if r['first_pair'][0] in (1,M-1)],squarefree_exact_controls=len(sf),multiplicity_controls=len(weights),examples=examples,rows=rows),sort_keys=True,indent=2))
