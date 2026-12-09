#!/usr/bin/env python3
"""Exact finite controls for packet-height radical-rank theorem. Not an H2 proof."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt
import json


def factor(n):
    out={}; p=2
    while p*p<=n:
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]=out.get(n,0)+1
    return out


def prime(n):return n>=2 and all(n%i for i in range(2,isqrt(n)+1))


def mobius(n):
    a=factor(n)
    return 0 if any(v>1 for v in a.values()) else (-1)**len(a)


def divs(n):
    return [j for j in range(1,n+1) if n%j==0]


def phi(n):
    z=n
    for p in factor(n):z=z//p*(p-1)
    return z


def packet_f(b,d):
    v=F(1)
    for t in divs(d):
        mu=mobius(d//t)
        if mu:
            z=F(5**(b*t)+1,5**(b*t))
            v=v*z if mu>0 else v/z
    return v


def packet_f_radical(b,d):
    m=d
    for p in factor(d):m//=p
    R=d//m
    v=F(1)
    for z in divs(R):
        mu=mobius(R//z)
        t=F(5**(b*m*z)+1,5**(b*m*z))
        v=v*t if mu>0 else v/t
    return v


def packet_Q(b,d):
    f=packet_f(b,d)
    z=f*5**(b*phi(d))
    assert z.denominator==1
    return z.numerator


@lru_cache(None)
def packet_Q_independent(b,d):
    """Direct integer long quotient, independent of the Mobius evaluation."""
    N=5**(b*d)+1
    for t in divs(d):
        if t>=d:continue
        prior=packet_Q_independent(b,t)
        assert N%prior==0
        N//=prior
    assert N>1
    return N


def ceil_ratio(x):return -(-x.numerator//x.denominator)

GAP_CALLS=0
@lru_cache(None)
def gap(h,cut,T,forbid):
    """Positive exact lower bound for nonrepresentable rational target T."""
    global GAP_CALLS
    GAP_CALLS+=1
    assert T!=1
    if T<1:return 1-T
    if h==0:return T-1
    bound=max(cut,2*h,ceil_ratio(F(4*h)/(T-1)))
    best=(T-1)/2
    for p in range(cut+1,bound+1):
        if p==5 or not prime(p) or gcd(p,forbid)!=1:continue
        child=T*p/(p+1)
        assert child!=1,(h,cut,T,forbid,p)
        candidate=F(p+1,p)*gap(h-1,p,child,forbid)
        if candidate<best:best=candidate
    return best


def tail(b,m,P):return F(1,5**(b*m*P))/(1-F(1,5**b))

checks=0
examples=[]
for b,d,c,eps,P in [
    (2,11,1,-1,11),(4,11,1,-1,11),
    (2,33,3,-1,11),(2,99,9,-1,11),
    (4,33,3,-1,11),(2,165,15,-1,11),
    (2,1155,15,1,7),(4,165,15,-1,11),
]:
    assert packet_f(b,d)==packet_f_radical(b,d)
    f=packet_f(b,d)
    core=packet_f(b,c)
    ratio=f/(core**eps)
    m=d
    for p in factor(d):m//=p
    eta=tail(b,m,P)
    assert eta<1 and 1-eta <=ratio<=1/(1-eta)
    Q=packet_Q(b,d)
    assert Q==packet_Q_independent(b,d)
    assert Q>1
    if c>1:assert Q%5==1
    examples.append(dict(b=b,d=d,c=c,epsilon=eps,m=m,escaping_min_prime=P,
                         numerator_digits=len(str(ratio.numerator)),
                         denominator_digits=len(str(ratio.denominator)),
                         geometric_error_bound_ok=True))
    checks+=6

# When m grows the normalized packet approaches 1 uniformly, regardless of prime rank.
large_m=[]
for b,d in [(2,9),(2,25),(2,49),(2,125),(4,9),(4,25),(4,49)]:
    f=packet_f(b,d)
    m=d
    for p in factor(d):m//=p
    eta=tail(b,m,1)
    assert 1-eta<=f<=1/(1-eta)
    large_m.append([b,d,m])
    checks+=2

# Rational target gap for h<=2: these are exact recurrence tests, not B(7,K).
small_gaps=[]
for h,T,M,expected in [
    (1,F(8,5),1,F(4,15)),
    (2,F(8,5),1,F(8,105)),
    (2,F(20,13),13,F(4,273)),
    (2,F(128,125),1,F(8,7379875)),
]:
    got=gap(h,2,T,M)
    assert got==expected,(h,T,M,got,expected)
    small_gaps.append(dict(h=h,target=str(T),forbid=M,gap=str(got)))
    checks+=1

# Exact inherited all-minimal e bounds and one-packet H7 caps.
assert 5**3<2**7
assert 25*125**18>16*128**18 and 25*125**19<16*128**19
assert 125*125**28>64*128**28 and 125*125**29<64*128**29
assert 5**3<=3*56<5**4 and 5**3<=3*87<5**4
assert 5**1<=3*5<5**2 and 5**1<=3*6<5**2
all_minimal=dict(e_2v='59*5^56',e_4v='90*5^87',
                 single_packet_e_2q=6*5**5, single_packet_e_4q=7*5**6)
checks+=6

record=dict(status='PASS',scope='exact rational controls; no H2 witnesses, not proof by finite enumeration',
    normalized_packet_examples=examples,large_m_regressions=large_m,
    exact_gap_examples=small_gaps,rational_gap_states=GAP_CALLS,
    exact_assertion_groups=checks,inherited_all_minimal_caps=all_minimal)
print(json.dumps(record,sort_keys=True,indent=2))
