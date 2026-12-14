#!/usr/bin/env python3
"""Exact arithmetic regression, not a finite-search proof of H2."""
from math import gcd, lcm, isqrt
from fractions import Fraction
from itertools import combinations
from hashlib import sha256
import json

counts = {"lcm_controls":0,"leaf_necessary_profiles":0,"leaf_admissible_pairs":0,"leaf_total_bounds":0,"actual_prime_leaf_divisions":0,"actual_prime_leaf_hits":0,"common_modulus_profiles":0,"spacing_pairs":0,"interval_products":0,"variance_identity":0,"known_single_five_balances":0}

# lcm(1,...,2m) divides lcm(1,...,m)*binom(2m,m).
from math import comb
L = 1
for m in range(1,257):
    L = lcm(L,m)
    if m & (m-1) == 0:
        assert L <= 1 << (2*m-2)
    L2 = lcm(*range(1,2*m+1))
    assert L*comb(2*m,m) % L2 == 0
    counts['lcm_controls'] += 1

# Enumerate a superset of possible mixed five-source leaves, using
# necessary conditions only. No primality or UPN assumption in this check.
for e in range(16,5001):
    D=1 << (( (e.bit_length()-1)//4 ).bit_length()-1)
    assert e >= 1 << (4*D)
    assert e < 1 << (8*D)
    M=lcm(*range(1,D+1))
    G=e//gcd(e,M)
    assert G*G >= e
    s=0
    for w in range(2,isqrt(e//2)+1,2):
        counts['leaf_necessary_profiles']+=1
        # Largest possible half-order for this w.
        nu=gcd(e,pow(5,w,e)-1)
        if (e//nu)%2==0 or pow(5,w*w) > 1<<nu:
            continue
        counts['leaf_admissible_pairs']+=1
        s+=w
        if e//nu <= D:
            assert nu%G==0 and pow(5,w,G)==1
        else:
            assert D*nu<e
    # s*log_2(e)<4e is checked without floating point.
    assert pow(e,s)<1<<(4*e)
    counts['leaf_total_bounds']+=1

# True prime leaf examples in a small range, using deterministic primality
# by trial division (all labels below 2*5^10).
def prime(n):
    if n<2: return False
    if n%2==0: return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))
for w in range(2,11,2):
    p=2*5**w-1
    if not prime(p): continue
    for e in range(1,6001):
        counts['actual_prime_leaf_divisions']+=1
        if pow(5,e,p)!=p-1: continue
        counts['actual_prime_leaf_hits']+=1
        assert pow(5,w*w)<=1<<e
        assert pow(2,e,p)==1

# Synthetic residue profiles. Construct all J<G for which J*5^w=1 mod G
# in a finite w-window; keep gcd(J,5)=1. These are not actual UPN roots.
for G in range(2,401):
    if G%5==0: continue
    seq=[]
    for w in range(1,65):
        J=pow(pow(5,w,G),-1,G)
        if J%5==0: continue
        seq.append((w,J))
    counts['common_modulus_profiles']+=1
    for (wi,Ji),(wj,Jj) in combinations(seq,2):
        assert (Jj*pow(5,wj-wi,G)-Ji)%G==0
        assert Jj*5**(wj-wi)>=G
        counts['spacing_pairs']+=1
    for i in range(len(seq)):
        prod=1
        for j in range(i,min(i+8,len(seq))):
            prod*=seq[j][1]
            assert 5**(seq[j][0]-seq[i][0])*prod >= G**(j-i)
            counts['interval_products']+=1
    # Exact variance/center identity (not the asymptotic argument).
    if seq:
        W=sum(w for w,_ in seq); r=len(seq)
        mu=Fraction(W,r)
        var=sum((Fraction(w)-mu)**2 for w,_ in seq)
        assert var==sum(w*w for w,_ in seq)-Fraction(W*W,r)
        counts['variance_identity']+=1

# Actual known UPNs of the exact single-five form, excluding e=0.
# 60=2^2*5*3, 87360=2^6*5*3*7*13; both e=1, plus Wall's e=4 example.
for n in (60,87360,146361946186458562560000):
    rem=n; fac={}; d=2
    while d*d<=rem:
        while rem%d==0:
            fac[d]=fac.get(d,0)+1; rem//=d
        d+=1
    if rem>1: fac[rem]=fac.get(rem,0)+1
    assert fac[2]>=1 and fac[5]>=1 and all(v==1 for p,v in fac.items() if p not in (2,5))
    P=set(fac)-{2,5}; a,e=fac[2],fac[5]
    assert __import__('math').prod(p**v+1 for p,v in fac.items())==2*n
    F2={p for p in P if (2**a+1)%p==0}; F5={p for p in P if (5**e+1)%p==0}
    def close(F):
        F=set(F); Q=list(F)
        while Q:
            p=Q.pop()
            for c in P:
                if (p+1)%c==0 and c not in F: F.add(c); Q.append(c)
        return F
    R5=set(F5); F2=close(F2); F5=close(F5)
    assert not F2&F5 and F2|F5==P
    def val(n,p):
        v=0
        while n%p==0: n//=p; v+=1
        return v
    X=val(2**a+1,5)+sum(val(p+1,5) for p in F2)
    WN=sum(val(p+1,5) for p in F5-R5)
    S=X+WN
    R=[p for p in R5 if val(p+1,5)>0 and any((p+1)%c==0 for c in P)]
    W=sum(val(p+1,5) for p in R)
    WL=sum(val(p+1,5) for p in R5 if val(p+1,5)>0 and not any((p+1)%c==0 for c in P))
    assert e==S+W+WL
    assert W*W<=S*e*len(R)
    counts['known_single_five_balances']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
