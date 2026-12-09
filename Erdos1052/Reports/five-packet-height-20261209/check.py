#!/usr/bin/env python3
"""Independent finite exact regression for the high-dyadic five-packet paper theorem.

Full statement is proved algebraically in PROOF.md. Finite tests are NOT H2 proofs.
Python standard library only; no internet, external packages, or assumed searches.
"""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt
import json


def prime(n):
    if n < 2:
        return False
    for t in range(2, isqrt(n)+1):
        if n%t == 0:
            return False
    return True


def factors(n):
    result={}
    p=2
    while p*p<=n:
        while n%p==0:
            result[p]=result.get(p,0)+1
            n//=p
        p=3 if p==2 else p+2
    if n>1: result[n]=result.get(n,0)+1
    return result


def divs(n):
    ds=[]
    for d in range(1,isqrt(n)+1):
        if n%d==0:
            ds.append(d)
            if d*d!=n:ds.append(n//d)
    return sorted(ds)


def phi(n):
    z=n
    for p in factors(n):z=z//p*(p-1)
    return z


def mobius(n):
    f=factors(n)
    return 0 if any(j>1 for j in f.values()) else (-1)**len(f)


@lru_cache(None)
def plus_packet(d, b):
    """Phi_(2d)(5^b) via direct odd plus-factor Möbius recurrence."""
    X=5**b
    value=X**d+1
    for t in divs(d):
        if t==d: continue
        q=plus_packet(t,b)
        assert value%q==0
        value//=q
    return value


def radical(n):
    out=1
    for p in factors(n): out*=p
    return out


def exact_v(n,p):
    i=0
    while n%p==0:
        n//=p;i+=1
    return i


rs=[]
packet_samples=0
for b in (2,4):
    for d in range(3,102,2):
        D=b*phi(d)
        Q=plus_packet(d,b)
        f=Fraction(Q,5**D)
        assert Fraction(23,24)<f<Fraction(24,23)
        assert Q%5==1 and Q%8==1 and Q%2==1 and Q>1
        assert exact_v(Q-1,5)==b*(d//radical(d))
        assert (Q-1)//(5**(b*(d//radical(d))))%5==mobius(radical(d))%5
        packet_samples+=1
        if d in (3,5,9,15,21,25,35):
            rs.append(dict(b=b,d=d,phi=phi(d),degree=D,mod5=Q%5,mod8=Q%8,leading_v5=exact_v(Q-1,5),initial_coefficient=(Q-1)//(5**exact_v(Q-1,5))%5))

# Recover leading valuation independently from cyclotomic divisor formula.
for v in rs:
    d=v['d']
    radical=1
    for p in factors(d): radical*=p
    assert v['leading_v5']==v['b']*(d//radical)
    assert v['initial_coefficient']==mobius(radical)%5

lo=Fraction(23,24)
hi=Fraction(48,23)
poss={}
for h in range(1,15):
    choices=[]
    for j in range(-20,10):
        r=Fraction(2**h*5**j) if j>=0 else Fraction(2**h,5**(-j))
        if lo<r<hi: choices.append([j,str(r)])
    poss[h]=choices
assert poss[1]==[[0,'2']]
assert poss[2]==[]
assert poss[3]==[[-1,'8/5']]
assert poss[4]==[]
assert poss[5]==[[-2,'32/25']]
assert poss[6]==[]

# Exhaust all prime leaf shapes below 79, without assuming primality of 2^h5^w-1 in general.
leaves=[]
nonprime_candidates=[]
for h in range(1,10):
    for w in range(0,9):
        ell=2**h*5**w-1
        if ell<79 and ell>=3:
            if prime(ell): leaves.append([ell,h,w])
            else: nonprime_candidates.append([ell,h,w])
assert sorted(ell for ell,_,_ in leaves)==[3,7,19,31]
assert Fraction(10,9)*Fraction(40,39)**3<Fraction(92,75)

# The one remaining H=5, leaf=7, two-root case has normalized leading constant 28/25,
# too large for any nonbase five packet. This check is exact, not decimal.
third_case_lower=Fraction(28,25)*Fraction(349,350)*Fraction(1249,1250)
assert third_case_lower>Fraction(24,23)

# Base packets and exact fixed source trees: 13->7 and 313->157->79.
assert plus_packet(1,2)==26
assert plus_packet(1,4)==626
assert all(prime(p) for p in (7,13,79,157,313))
assert 13+1==2*7 and 7+1==2**3
assert 313+1==2*157 and 157+1==2*79 and 79+1==2**4*5

# Check exact e-unrestricted mixed five-root leaf quadratic inequality at two
# independently known prime examples, not full E/H2 witnesses.
five_leaf=[]
for w,e in ((4,312),(6,868)):
    p=2*5**w-1
    assert prime(p)
    assert pow(5,e,p)==p-1
    t,r=divmod(e,w)
    assert (5**r+2**t)%p==0
    assert 2**t>=9*5**(w-1)-1
    min_t=(9*5**(w-1)-2).bit_length()
    assert t>=min_t and e>=w*min_t
    five_leaf.append(dict(w=w,p=str(p),e=e,min_e_from_bound=w*min_t,e_div_w=t,remainder=r))

# Exact high-dyadic H2 minimum X evaluations with integer comparisons
# rather than floating-point logarithms: Y=floor(X log_2 5) iff 2^Y<5^X<2^(Y+1).
assert 2**11<5**5<2**12
assert 2**13<5**6<2**14
for tau in range(2,14):
    for s in (1,2):
        Hbase=4 if s==1 else 6
        needed=Hbase+7*(tau-1)
        X=1
        while 5**X<2**needed:X+=1
        assert 5**X>=2**needed and (X==1 or 5**(X-1)<2**needed)
        if tau==2: assert X==(5 if s==1 else 6)

print(json.dumps(dict(status='PASS',scope='finite exact arithmetic controls, no actual H2 example and no Lean verification',
                      cyclotomic_packet_samples=packet_samples,
                      small_leaf_shapes=leaves,
                      nonprime_leaf_candidates=nonprime_candidates,
                      possible_low_dyadic_signature={str(k):v for k,v in poss.items() if k<=10},
                      five_source_root_leaf_controls=five_leaf,
                      packet_data=rs,
                      f_interval=['23/24','24/23'],
                      H5_without_7_upper=str(Fraction(10,9)*Fraction(40,39)**3),
                      H5_floor='92/75',
                      H5_two_root_f_lower=str(third_case_lower),
                      high_k_H2_minimum_X={'e=2v':5,'e=4v':6}),indent=2,sort_keys=True))
