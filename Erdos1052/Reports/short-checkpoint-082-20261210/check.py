#!/usr/bin/env python3
"""Exact rational margins and independent integer identity checks.
Synthetic labels need not be prime; no H2 witnesses are asserted.
"""
from fractions import Fraction as F
from collections import Counter
from math import gcd, isqrt
from random import Random
import json

A=F('0.082'); b=F('0.082001'); l=F('0.396614'); Y=2*(1+b)/3
K=10**7
M={
 'finite_jump': ((1-A)*F('4.36')-4, 10),
 'generic_endpoint': (F('.358')-A*F('4.36'),1),
 'medium_large_x': (1-5*b+2*b*F('.1')-(1-b)*F('.66'), 8*b),
 'small_y': (1-5*b-F('.5'), 8*b),
 'small_x_qd2': (1-5*b-2*F('.1'), 8*b+1),
 'small_x_y': (F('.5')-2*F('.1')-2*b, 4),
 'large_y_qd2': ((2-b)*F('.66')-1-3*b, 3+6*b),
 'large_y_d1': (F('.66')-2*b, 2),
 'large_y_sorted_q': (1-4*b-(1-b)*Y, 2*(1-b)+7*b),
 'large_y_sorted_r': (1-5*b-b*b-(1-F('2.5')*b)*Y, 2*(1-F('2.5')*b)+10*b),
 'cofactor_large': (1-10*b, 2+8*b),
 'height_mod4': (1-b-Y, 4),
 'same_root_d1': (1-l-2*b, 2),
 'same_root_small_term': (1-l-2*b, 5),
 'same_root_big_term': (1-(2-b)*l-3*b+b*b, 2*b+1),
 'same_root_large_cofactor': (1-l-F('.358'), 1),
 'same_root_large_term': (1-l-F('.358'), 1),
 'same_root_h_margin': (1-2*l-2*b, 2),
 'no_switch': (l*(3-b-l)-1, 1),
 'pure_leaf_survives': (1-b-F('.358'), 2),
 'pure_leaf_consumed': (1-2*b-F('.358'), 6),
 'small_d_d2': (1-5*b, 8*b),
 'first_sorted_low_endpoint': (2*(1-A)-1, 2),
 'second_sorted_low_endpoint': (3*(1-A)-2, 5),
}
# The first two margins have actual additive errors 9+d0 and log2 D;
# at k>=10^7(1+ceil log2 D), both are <=10*k/10^7.
for n,(c,t) in M.items():
    assert c>0 and K*c>t,(n,c,t)

def v2(n): return (n&-n).bit_length()-1

def good(d,k): return d>0 and d**500<=1<<(41*k)

def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))

cnt=Counter(exact_rational_margins=len(M)); rng=Random(1052082)

def independent(C,q,r,h,j,actual_prime=False):
    Q=C*q*r; k=Q.bit_length()-1; d=Q-(1<<k)
    H=1<<h; J=1<<j; p=H*q-1; s=J*r-1
    d1=H*d-C*r; d2=J*d1-C*p; k2=k+h+j
    E=J*d-C*q
    assert d2==C*p*s-(1<<k2)==H*J*d-C*(H*q+J*r-1)
    assert E*d1==C*(1<<k)+d*d2
    assert (q*d2+E)%(1<<min(h,k))==0
    assert (q*r*d2-d)%(1<<min(h,j,k))==0
    assert (d2-C)%min(H,J)==0
    cnt['independent_identities']+=1
    if d1<=0 or d2<=0: return
    assert E>0 and J*d>C*q
    # Swapping independent updates preserves positivity.
    assert J*d-C*q>0
    cnt['positive_independent']+=1
    if actual_prime: cnt['prime_local_independent']+=1
    # Test the exact upper estimate for E, without logarithms, when d<=2^(m-1).
    m=min(h,k)
    if d<=1<<(m-1):
        assert q*d1>=1<<(m-1)
        if d*d2<C*(1<<k):
            assert E*(1<<(m-1))<2*C*(1<<k)*q
            if q*d2<1<<(m-1):
                assert E>=1<<(m-1)
                assert (1<<(2*m)) * r < 16*(1<<(2*k))
                cnt['cancellation_gap']+=1
    if d2<min(H,J):
        cnt['defect_below_both_moduli']+=1
        if C>=min(H,J):
            # Rename so the minimum multiplier is J.
            Qq,Rr,hh,jj,JJ=(q,r,h,j,J) if h>=j else (r,q,j,h,H)
            u=(C-d2)//JJ
            assert u>=1 and C-d2==u*JJ
            value=d-u*Qq
            assert value>0 and (JJ*value)%(1<<min(hh,k))==0
            assert Qq<d and Rr<2*d*d
            cnt['large_cofactor_branch']+=1
        else:
            assert C==d2==1
            cnt['small_cofactor_branch']+=1
    if good(d,k) and good(d2,k2):
        if p<=s: assert (1<<k2)*q*q*r<=1<<(4*k+8)
        else: assert (1<<k2)*r*r*q<=1<<(4*k+8)
        cnt['good_endpoint_independent']+=1

# Broad synthetic profiles, including bad intermediate defects.
for _ in range(18000):
    C,q,r=(2*rng.randrange(1,1<<rng.randrange(2,11))+1 for _ in range(3))
    if q==r: continue
    independent(C,q,r,rng.randrange(1,16),rng.randrange(1,16))
# Deliberately construct the large-cofactor congruence branch via small search.
for C in range(3,100,2):
    for q in range(3,16,2):
        for r in range(q+2,20,2):
            for h in range(1,5):
                for j in range(1,5):
                    independent(C,q,r,h,j)
# Targeted low terminal defect: choose C by rounding 2^(k+h+j)/(p*s)
# up to an odd integer. These are arithmetic fixtures, not exact E solutions.
for q in range(3,22,2):
    for r in range(q+2,24,2):
        for h in range(1,7):
            for j in range(1,7):
                p=(1<<h)*q-1; s=(1<<j)*r-1
                for k in range(8,100):
                    C=((1<<(k+h+j))//(p*s)+1)|1
                    d2=C*p*s-(1<<(k+h+j))
                    if C*q*r>>k==1 and 0<d2<min(1<<h,1<<j):
                        independent(C,q,r,h,j)
# Small initial defect, choose C by rounding 2^k/(qr) up to an odd integer,
# and choose the minimal positive heights for both updates.
for _ in range(6000):
    q=2*rng.randrange(1,100)+1; r=2*rng.randrange(1,200)+1
    if q==r: continue
    k=rng.randrange(16,200); C=((1<<k)//(q*r)+1)|1
    if C*q*r>>k!=1: continue
    d=C*q*r-(1<<k)
    h=max(1,(C*r//d).bit_length()); H=1<<h
    d1=H*d-C*r
    if d1<=0: continue
    j=max(1,(C*(H*q-1)//d1).bit_length())
    independent(C,q,r,h,j)
# Genuine prime labels (local fixtures only).
primes=[p for p in range(3,120,2) if prime(p) and p!=5]
for q in primes:
    for r in primes:
        if r<=q: continue
        for h in range(1,6):
            p=(1<<h)*q-1
            if p in (q,r,5) or not prime(p): continue
            for j in range(1,6):
                s=(1<<j)*r-1
                if s in (q,r,p,5) or not prime(s): continue
                independent(1,q,r,h,j,True)
# Same-root blocks, test generalized cofactor inequality for S<=k.
for _ in range(16000):
    q=2*rng.randrange(1,2000)+1; C=2*rng.randrange(1,2000)+1
    Q=C*q; k=Q.bit_length()-1; d=Q-(1<<k)
    h=rng.randrange(1,20); j=rng.randrange(0,20); H=1<<h; J=1<<j
    B=1 if j==0 else J+1; U=H*J; S=h+j
    d1=H*d-C; d2=U*d-B*C
    assert d2==C*(U*q-B)-(1<<(k+S))
    assert q*d2+B*d==U*q*d-B*(1<<k)
    assert (q*d2+B*d)%(1<<min(S,k))==0
    cnt['same_root_identities']+=1
    if d1<=0 or d2<=0: continue
    if j: assert d2==J*d1-C
    if S<=k:
        assert B*Q<=B*q*d*d+q*q*d*d2
        cnt['same_root_cofactor']+=1
    if d2<C:
        assert d1<C and H*d<2*C
        cnt['same_root_height']+=1
# Construct small positive endpoint defects on one ray.
for q in range(3,50,2):
    for h in range(1,7):
        for j in range(0,7):
            J=1<<j; B=1 if j==0 else J+1; U=(1<<h)*J
            for k in range(8,60):
                C=((1<<(k+h+j))//(U*q-B)+1)|1
                Q=C*q; d=Q-(1<<k)
                if Q>>k!=1 or d<=0: continue
                d1=(1<<h)*d-C; d2=U*d-B*C
                if d1<=0 or not 0<d2<C: continue
                assert d1<C and (1<<h)*d<2*C
                assert (q*d2+B*d)%(1<<min(h+j,k))==0
                cnt['same_root_height']+=1
# Terminal plus-power factor parity controls.
for k in range(4,100):
    if k%2: assert ((1<<k)+1)%3==0
    else:
        n=(1<<k)+1
        for p in primes:
            if n%p==0: assert p%4==1
    cnt['plus_power_parity']+=1
print(json.dumps({'counts':dict(sorted(cnt.items())), 'minimum_margin':str(min(c for c,_ in M.values())), 'scope':'finite exact controls, not a proof by enumeration or H2 witnesses'},sort_keys=True))
