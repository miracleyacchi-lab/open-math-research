#!/usr/bin/env python3
"""Independent binomial and rational-series checks of the proof's arithmetic."""
from fractions import Fraction
from math import comb,prod,factorial,isqrt
from itertools import product
from random import Random
import json

def valuation(x,p=5):
    assert x
    if isinstance(x,Fraction):return valuation(x.numerator,p)-valuation(x.denominator,p)
    x=abs(x);z=0
    while x%p==0:x//=p;z+=1
    return z

def fs(n):
    out=[]
    for q in range(2,isqrt(n)+1):
        if n%q:continue
        k=0
        while n%q==0:n//=q;k+=1
        out.append((q,k))
    if n>1:out.append((n,1))
    return out

def mob_divisors(n):
    for f in range(1,n+1):
        if n%f:continue
        r=fs(n//f)
        if any(k>1 for q,k in r):continue
        yield f,(-1)**len(r)

# Evaluate normalized source using binomial expansion rather than modular
# exponentiation or division of a residue modulo a higher power of 5.
def source(f,h):
    return sum((-1)**(i+1)*comb(f,i)*5**(i-1) for i in range(1,min(f,h)+1))%(5**h)
def nonfive1(f,h):
    assert f%4==1
    t=sum(comb((f-1)//4,i)*(-5)**i for i in range(min((f-1)//4,h-1)+1))%(5**h)
    return (1+2*t*(t-1))%(5**h)

def mv(fac,h,fn):
    qlist=[q for q,m in fac];d=prod(q**m for q,m in fac);mod=5**h
    # Recursive multiplicative finite differences at each prime. All values
    # are 5-units; no integer equality is inferred from a modular test.
    def diff(f,i):
        if i==len(qlist):return fn(f,h)
        q=qlist[i]
        return diff(f,i+1)*pow(diff(f//q,i+1),-1,mod)%mod
    return diff(d,0)

def verify(fac):
    d=prod(q**m for q,m in fac);phi=prod((q-1)*q**(m-1) for q,m in fac)
    u=valuation(phi);h=u+4;mod=5**h
    Q=mv(fac,h,source)
    assert valuation(Q-1)==u+1
    signed=all(q%4==1 for q,m in fac);rescue=zero=False
    if signed:
        B=mv(fac,h,nonfive1);S=Q*pow(B,-1,mod)%mod
        M2moment=prod(q**(2*(m-1))*(q*q-1) for q,m in fac)
        # Test the second coefficient as a valuation of the entire integer
        # moment difference, not by reusing the primary product ratio formula.
        z=6*phi-M2moment
        if z%5**(u+1):
            assert valuation(S-1)==u+2
            assert ((S-1)//5**(u+2))*48%5==(z//5**u)%5
            rescue=(u%2==1)
        else:
            assert (S-1)%5**(u+3)==0
            zero=True
    return u%2==0,signed,rescue,zero

exact=total=even=signed=rescue=zero=0
for d in range(3,2502,2):
    if d%5==0:continue
    fac=fs(d)
    if len(fac)<2:continue
    q=Fraction(1);b=Fraction(1)
    for f,mu in mob_divisors(d):
        q*=Fraction(4**f+1)**mu
        chi=1 if f%8 in (1,7) else -1
        b*=Fraction(2**f-chi*2**((f+1)//2)+1)**mu
    assert q.denominator==b.denominator==1 and q.numerator%b.numerator==0
    phi=prod((q-1)*q**(m-1) for q,m in fac)
    assert valuation(q.numerator-1)==valuation(phi)+1
    a,c,r,z=verify(fac);even+=a;signed+=c;rescue+=r;zero+=z;total+=1;exact+=1
# Same deterministic inputs as the primary, evaluated differently.
primes=[q for q in range(3,2500,2) if q!=5 and fs(q)==[(q,1)]]
rng=Random(1052)
for i in range(4000):
    ps=primes if i%2==0 else [q for q in primes if q%4==1]
    fac=[(q,rng.randint(1,6)) for q in rng.sample(ps,rng.randint(2,6))]
    a,c,r,z=verify(fac);even+=a;signed+=c;rescue+=r;zero+=z;total+=1

# Coefficients of log series by formal derivative recurrence. Evaluate using
# lambda=5 (the proof uses lambda=log(-4), with exactly the same valuation).
# General v5 bounds used in the proof hold for any unit multiplier of 5.
N=80
F=Fraction

def log_series(coef):
    out=[F(0)]*(N+1)
    for n in range(1,N+1):
        out[n]=coef[n]-sum((F(j,n)*out[j]*coef[n-j] for j in range(1,n)),F(0))
    return out
x=log_series([F(5**n,factorial(n+1)) for n in range(N+1)])
y=log_series([F(1)]+[F(2*(2**n-1)*5**n,4**n*factorial(n)) for n in range(1,N+1)])
assert x[1]==F(5,2) and x[2]==F(25,24)
assert y[1]==F(5,2) and y[2]==F(25,16)
for n in range(3,N+1):
    assert x[n]==0 or valuation(x[n])>=3
    assert y[n]==0 or valuation(y[n])>=3
out=dict(exact_small=exact,total_modular=total,even_valuation=even,signed_checked=signed,signed_rescued=rescue,signed_coefficient_zero=zero,formal_series_coefficients=2*N)
a=json.load(open('audit.json'))
for key,value in out.items():
    if key!='formal_series_coefficients':assert a[key]==value,(key,value,a[key])
print(json.dumps(out,indent=2,sort_keys=True))
