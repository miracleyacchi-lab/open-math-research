from math import gcd
from fractions import Fraction
from random import Random

def isprime(p):
    if p<2:return False
    d=2
    while d*d<=p:
        if p%d==0:return False
        d+=1
    return True

def order(b,p):
    x=b%p; j=1
    while x!=1:
        x=x*b%p; j+=1
    return j

gcds=0
for a in range(1,120,2):
    for e in range(4,200,8):
        g=gcd(a,e)
        assert gcd(2**e-1,2**a+1)==2**g+1
        gcds+=1

# All divisor instances of affine root form (including composite p).
aff=0
for C in range(2,101,2):
    for w in range(1,9):
        p=C*5**w-1
        for N in range(1,201):
            if pow(5,N,p)!=p-1: continue
            assert 2*w<=N
            assert 5**(7*w*w-w)<=C**(7*(N-w))
            aff+=1

# Genuine leaf roots and half-order packets with small w.
leaf=0; agg=0
for w in range(2,9,2):
    p=2*5**w-1
    if not isprime(p): continue
    o=order(5,p)
    if o%8 or (o//8)%2==0: continue
    d=o//8
    if d<=1: continue
    N=4*d
    gp=gcd(d,w)
    assert order(2,p)==8*d//gcd(8*d,w)
    assert w% d!=0
    assert pow(2,N,p)==1
    assert pow(5,N,p)==p-1
    if w%4==2: assert pow(2,2*d//gp,p)==p-1
    elif w%8==4: assert pow(2,d//gp,p)==p-1
    else: assert pow(2,d//gp,p)==1
    leaf+=1
    for k in range(1,10,2):
        e=N*k
        # avoid computing huge powers, use modular implication
        assert pow(2,e,p)==1 and pow(5,e,p)==p-1
        agg+=1

# Identity behind convex bound, exact rationals.
rng=Random(20261216)
algebra=0
for _ in range(20000):
    K=rng.randrange(1,101)
    U=rng.randrange(2*K,2000*K)
    B=rng.randrange(1,2000)
    ell=rng.randrange(1,2000)
    e=U+B+ell
    lhs=(Fraction(U)-Fraction(K,7))**2-(K*e-U)*B
    rhs=(Fraction(e-ell)-Fraction(K,7))**2-(Fraction((K+1)*e-ell)-Fraction(2*K,7))*B
    assert lhs==rhs
    assert Fraction((K+1)*e-ell)-Fraction(2*K,7)>0
    algebra+=1
print(f"gcd identities {gcds}; affine divisor controls {aff}; genuine leaf order controls {leaf}; leaf exponent lifts {agg}; convex algebra controls {algebra}")
print("all exact finite regressions passed (not proof of BCZ or absolute bounds)")
