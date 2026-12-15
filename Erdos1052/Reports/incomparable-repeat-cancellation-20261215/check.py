#!/usr/bin/env python3
"""Exact arithmetic controls. Synthetic paths/implanted congruences are not H2 witnesses."""
from math import gcd,prod,isqrt
from fractions import Fraction
from random import Random
import sympy as sp
rng=Random(10521215)

def affine(ms):
    A=1; C=0
    for m in ms:A*=m;C=m*C+1
    assert 0<=C<A
    return A,C

def val(x,b):
    n=0
    while x and x%b==0:n+=1;x//=b
    return n

def solution(A,B,m):
    """One positive integer x with A*x=B mod m, if solvable."""
    g=gcd(A,m)
    if B%g:return None
    mm=m//g
    return (B//g*pow((A//g)%mm,-1,mm))%mm or mm if mm>1 else 1

affine_checks=repeat_congruences=single_congruences=nonzero=cancel=0
for b,c,d in [(2,5,3),(5,2,2)]:
    for _ in range(12000):
        anc=[2**rng.randint(1,4)*5**rng.randint(0,2)*rng.choice([1,7,13,19]) for _ in range(rng.randrange(5))]
        A,C=affine(anc);ha=val(A,b)
        ms=[2**rng.randint(1,4)*5**rng.randint(0,2) for _ in range(rng.randrange(1,5))]
        M,V=affine(ms);t=gcd(M-1,V);G=(M-1)//t;U=V//t;k=rng.randint(2,5);Z=M**k
        h=val(Z,b);w=val(Z,c)
        q=rng.randint(3,200);P=rng.randint(1,200)
        p=q
        for m in ms*k:p=m*p-1
        r=A*p-C
        assert G*r==A*Z*(G*q-U)+A*U-G*C
        assert abs(Fraction(U,G)-Fraction(C,A))<=1
        affine_checks+=1
        # Implant only congruence, not a full source equation.
        pe=solution(d*(A*U-G*C),G,b**(ha+h))
        if pe is not None:
            L=pe*(A*U-G*C);z=d*L-G
            assert z%b**(ha+h)==0
            repeat_congruences+=1
            if z:
                assert b**(ha+h)<=abs(z)<=(d+1)*G*pe*A
                assert b**h<=(d+1)*G*pe*(A//b**ha)
                assert b**h<=(d+1)*M*pe*(A//b**ha)
                nonzero+=1
            else:
                # Cancellation identity alone forces divisibility g0|A,
                # but PURE repeat also needs the full source equation (below).
                assert G%(d*pe)==0
                g0=G//(d*pe);assert A%g0==0
                cancel+=1
        u=rng.randint(0,14);pe=solution(d*(A+C),-1,b**(ha+u))
        if pe is not None:
            v=d*pe*(A+C)+1
            assert v%b**(ha+u)==0
            assert b**(ha+u)<=v<=(2*d+1)*pe*A
            assert b**u<=(2*d+1)*pe*(A//b**ha)
            single_congruences+=1

# Implant full cancellation at arithmetic controls outside the odd-a label constraints.
# b=2,d=3,M=4,G=3,U=1,A=P=1,C=0, q=(2^l+1)/3, odd l.
full_cancel=0
for k in range(2,30):
    for l in range(1,40,2):
        q=(2**l+1)//3; a=2*k+l; G=3;U=1;Z=4**k;A=P=1;C=0
        if q<3:continue
        assert 3*P*(A*U-G*C)==G
        g0=G//(3*P)
        assert (A//g0)*Z*(G*q-U)==2**a
        r=Fraction(Z*(G*q-U)+U,G)
        assert 3*r==2**a+1
        full_cancel+=1

# Exhaustive bounded pure-template order eligibility vs exact factor/gcd classification.
# These are source factorizations alone, not admitted complete forests.
sources=trials=hits=prime_axis=power_axis=0
for a in range(5,81,2):
    n=2**a+1; factors=sp.factorint(n)
    if any(x!=1 for x in factors.values()):continue
    sources+=1
    for r0 in factors:
        if r0==3:continue
        S=n//r0
        for t0 in range(2,a,2):
            trials+=1
            if pow(2,t0,S)!=1:continue
            hits+=1;g=gcd(a,t0)
            assert S==2**g+1 and r0==(2**a+1)//(2**g+1)
            af=sp.factorint(a)
            assert len(af)==1
            ell,alpha=next(iter(af.items()))
            assert g==a//ell and t0%(2*g)==0
            if alpha==1:
                assert S==3;prime_axis+=1
            else:power_axis+=1
            for k in range(2,a//t0+1):
                if k*t0<a:assert 2*k<ell

# Check actual local EVEN word with G divisible3 (not a full H2 candidate).
arr=[9241]
for m in (2,32,2,32):arr.append(m*arr[-1]-1)
assert arr==[9241,18481,591391,1182781,37848991]
assert all(sp.isprime(x) for x in arr)
assert all(x%3==1 for x in arr)
M,V=affine([2,32]);G=(M-1)//gcd(M-1,V)
assert (M,V,G)==(64,33,21)

# Rational mixed chain budget: test direct exact finite profiles, no logarithms/floats.
chains=0
for _ in range(10000):
    h0=rng.randrange(1000); L=rng.randrange(500)
    lambdas=[Fraction(1) if rng.random()<.5 else Fraction(k-1,k) for k in (rng.randint(2,40) for _ in range(rng.randint(1,15)))]
    hs=[rng.randrange((Fraction(h0+L,l)).__floor__()+1) for l in lambdas]
    J=sum(1/l for l in lambdas)
    H=h0+sum(hs)
    assert h0>=(H-J*L)/(1+J)
    chains+=1

print("affine expansions",affine_checks,"implanted repeat congruences",repeat_congruences,"nonzero",nonzero,"zero",cancel)
print("implanted singleton congruences",single_congruences,"full algebraic cancellation controls",full_cancel)
print("squarefree odd source factorizations",sources,"divisibility tests",trials,"hits",hits,"prime axis (P=1)",prime_axis,"proper prime power",power_axis)
print("local even-word primes",arr,"reduced denominator",G)
print("mixed chain profiles",chains)
print("PASS; local and implanted controls are not H2 solutions")
