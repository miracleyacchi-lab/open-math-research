#!/usr/bin/env python3
"""Independent checks of the integer bounds and root algebra."""
import json
from math import isqrt,prod
from fractions import Fraction

def bits(n):
    z=0
    while n:z+=1;n//=2
    return z

def vq(n,q):
    assert n
    z=0
    while n%q==0:n//=q;z+=1
    return z

def isprime(n):
    if n<2:return False
    if n%2==0:return n==2
    if n%3==0:return n==3
    for p in range(5,isqrt(n)+1,6):
        if n%p==0 or n%(p+2)==0:return False
    return True

# Direct orbit enumeration for small moduli, independent of order reduction.
orbit=0
for q in range(7,48):
    if not isprime(q):continue
    for beta in (2,5):
        t=next(i for i in range(1,q) if pow(beta,i,q)==1)
        u=vq(beta**t-1,q)
        for m in range(1,4):
            modulus=q**m;x=beta%modulus;k=1
            while x!=1:
                x=x*beta%modulus;k+=1
                assert k<=q**(m-1)*(q-1)
            assert k==t*q**max(0,m-u);orbit+=1

# Recompute the strict upper bound using the loop bit-length and rational
# inequalities. Verify each reported example and the threshold at the endpoint.
a=json.load(open('audit.json'));examples=0
for z in a['examples']:
    q,K=z['q'],z['K'];r=z['root_cap'];c=r+1
    assert prod(6*i+1 for i in range(1,c))<=K<prod(6*i+1 for i in range(1,c+1))
    u=max(vq(2**(q-1)-1,q),vq(5**(q-1)-1,q));assert z['lifting']==u
    D=(3+bits(K))*(2**44*(1+bits(q)))**c
    B=D*(u+1)**c;g=bits(q)-1
    s=z['exponent_strict_upper']-u
    assert s==max(16,-(-4*c*c//(g*g)),-(-2*bits(B)//g))
    assert q**s>B*s**c
    assert q**s>(3+bits(K))*(2**44*(1+bits(q**(u+s))))**c
    examples+=1

# Verify all ordinary root labels and normalized products from the independent
# data in the first execution. Check reduced-fraction 2-adic nonvanishing.
packets=prefixes=0
for z in a['packets']:
    q,m,d=z['q'],z['m'],z['d'];assert d==q**m
    roots=z['roots'];ps=[r[0] for r in roots]
    Q=prod(ps);assert Q*(5**(d//q)+1)==5**d+1
    H=W=0;J=1
    for p,h,w,j in roots:
        assert isprime(p) and p+1==2**h*5**w*j
        assert j%2 and j%5
        assert pow(5,d,p)==p-1 and pow(5,2*d//q,p)!=1
        assert (p-1)%(2*d)==0
        H+=h;W+=w;J*=j
    assert (H,W,J)==(z['H'],z['W'],z['J'])
    scale=6 if m==1 else 1
    exponent=d if m==1 else d-d//q
    D=d if m==1 else d//q
    V=Fraction(scale*2**H*5**W*J,5**exponent)
    for i in range(len(ps)+1):
        f=Fraction(prod(p+1 for p in ps[:i]),prod(ps[:i]))
        lam=V/f-1
        assert lam!=0
        if i<len(ps):
            vf=V/f
            assert vq(vf.numerator,2)>0 and vf.denominator%2==1
            rest=Fraction(prod(p+1 for p in ps[i:]),prod(ps[i:]))
            assert rest-1<=2*sum((Fraction(1,p+1) for p in ps[i:]),Fraction(0))
            assert abs(lam)<=3*(Fraction(len(ps)-i,ps[i]+1)+Fraction(1,5**D))
        else:assert lam==Fraction(scale*Q,5**exponent)-1
        prefixes+=1
    packets+=1

# Explicit conditional q bound under both orders >= q^theta.
# Verify endpoint comparisons for theta=1/2,1/3,1/5 and representative K.
qend=0
for K in (1,7,50000,10**12,10**50):
    r=0;P=1
    while P*(6*(r+1)+1)<=K:r+=1;P*=6*r+1
    c=r+1;B=(3+bits(K))*2**(45*c)
    for b in (2,3,5):
        E=max(16,16*c*c*b*b,4*bits(B)*b)
        assert 2**(E-1)>(B*E**c)**b
        qend+=1

# Check leaf parity argument on all prime Mersenne labels with h<=19.
leaf_checks=0
for h in range(2,20):
    p=2**h-1
    if p<7 or not isprime(p):continue
    # Exact order of 5 by divisor search, and check the odd-e possible parity.
    n=p-1;fac=[];d=2
    while d*d<=n:
        while n%d==0:fac.append(d);n//=d
        d+=1
    if n>1:fac.append(n)
    divisors={1}
    for d in fac:divisors|={x*d for x in divisors}
    order5=next(d for d in sorted(divisors) if pow(5,d,p)==1)
    if order5%4==2:
        assert h%4==3;leaf_checks+=1

print(json.dumps(dict(direct_lifting_orbits=orbit,examples=examples,independent_packets=packets,
    independent_prefixes=prefixes,conditional_q_endpoint_controls=qend,mersenne_parity_controls=leaf_checks,
    all_passed=True),sort_keys=True,indent=2))
