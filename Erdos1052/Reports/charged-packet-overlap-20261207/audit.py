from collections import Counter
from functools import lru_cache
from itertools import product, combinations
from math import gcd, prod
from fractions import Fraction
import json, random
from sympy import factorint, divisors, mobius, totient

@lru_cache(None)
def fac(n):
    return tuple((int(p),int(k)) for p,k in sorted(factorint(n).items()))
def val(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k
def omega(n):return len(fac(n))
def Omega(n):return sum(k for _,k in fac(n))
def tau(n):return prod(k+1 for _,k in fac(n))
def odd_rad_count(n):return sum(omega(int(d))%2 for d in divisors(n))
def ds(n):return tuple(map(int,divisors(n)))
@lru_cache(None)
def closure(Q):
    supply={p:k for p,k in fac(Q) if p not in (2,5)}
    pending=list(supply);seen=set()
    while pending:
        p=pending.pop()
        if p in seen:continue
        seen.add(p)
        for q,k in fac(p+1):
            if q not in (2,5):
                supply[q]=supply.get(q,0)+k;pending.append(q)
    return frozenset(seen) if all(k==1 for k in supply.values()) else None
def W(S):return sum(val(p+1,5) for p in S)
def H(S):return sum(val(p+1,2) for p in S)
@lru_cache(None)
def packet(beta,b,d):
    num=den=1
    for j in ds(d):
        s=int(mobius(d//j))
        if s==1:num*=beta**(b*j)+1
        if s==-1:den*=beta**(b*j)+1
    assert num%den==0
    return num//den

def roots(Q):return frozenset(p for p,k in fac(Q) if p not in (2,5))
def charged(Q):
    assert closure(Q) is not None
    return frozenset(p for p in roots(Q) if W(closure(p))>0)

counts=Counter()
# The purely combinatorial argument: private axes and divisor profiles, independent of sizes.
rng=random.Random(1052)
for _ in range(5000):
    primes=(3,5,7,11,13,17)
    j={p:rng.randrange(5) for p in primes}
    v=prod(p**k for p,k in j.items())
    axes=rng.sample(primes,rng.randrange(2,len(primes)+1))
    r=len(axes); O=[]; B=[]; J=[]
    for q in axes:
        vv=v//q**j[q]
        o=odd_rad_count(vv); O.append(o)
        B.append(1+o*(o+1)//2);J.append(tau(vv))
        assert tau(vv)<=B[-1] and Omega(vv)<=o
        # Count explicit new divisor packets. Multipliers are pairwise coprime.
        t=q**rng.randrange(1,4)
        actual=set(ds(v*t))-set(ds(v))
        chosen={q**(j[q]+1)*d for d in ds(vv)}
        assert len(chosen)==tau(vv) and chosen<=actual
        ev={q**(j[q]+1)*d for d in ds(vv) if omega(d)%2}
        assert len(ev)==o and all(omega(d)%2==0 for d in ev)
        counts['axis_packet_controls']+=1
    assert tau(v)**(r-1)<=prod(J)
    assert tau(v)**(r-1)<=prod(B)
    assert (r-1)*Omega(v)<=sum(O)
    counts['family_profile_controls']+=1
# Positive/zero charge steps: adjacent zero steps forbidden, integer packing.
for n in range(1,15):
    for word in product((0,1),repeat=n):
        if any(word[i]==word[i+1]==0 for i in range(n-1)):continue
        assert n<=2*sum(word)+1
        counts['zero_step_word_controls']+=1
# Cyclotomic normalization and ordinary roots on finite local sources.
# These finite ranges are NOT hypotheses in the proof.
local={}
for beta,N in ((2,32),(5,12)):
    A={}
    for n in range(1,N+1):
        Q=beta**n+1; S=closure(Q);counts['local_source_tests']+=1
        if S is None:continue
        b=2**val(n,2);u=n//b
        allpack=[packet(beta,b,d) for d in ds(u)]
        assert prod(allpack)==Q
        R=roots(Q)
        for d,T in zip(ds(u),allpack):
            assert closure(T) is not None
            if d>1:assert roots(T)
            counts['admissible_packet_controls']+=1
        A[n]=(R,charged(Q));counts['admissible_local_sources']+=1
    local[str(beta)]=list(A)
    for a,(R,C) in A.items():
        for z,(RR,CC) in A.items():
            if a>=z or val(a,2)!=val(z,2):continue
            g=gcd(a,z); b=2**val(a,2);u=g//b
            Q=beta**g+1
            assert roots(Q)==R&RR and charged(Q)==C&CC
            counts['same_dyadic_gcd_pairs']+=1
            if a==g or z==g:continue
            m1=len(R-RR);m2=len(RR-R)
            assert tau(u)<=m1*m2
            assert tau(a//b)<=tau(u)+m1 and tau(z//b)<=tau(u)+m2
            counts['local_incomparable_all_root_pairs']+=1
            if beta==2:
                for s,Ci,Cj in [(a,C,CC),(z,CC,C)]:
                    L=len(Ci-Cj);dc=val(2**s+1,5)-val(2**g+1,5)
                    assert Omega(s//g)<=2*(L+dc)+1
                    counts['local_increment_count_controls']+=1
# Exact known full balances, only outside H2.
for a,e in ((2,1),(6,1),(18,4)):
    S=closure(2**a+1);T=closure(5**e+1)
    assert S is not None and T is not None and not S&T
    P=S|T
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    counts['known_E_controls_outside_H2']+=1
print(json.dumps({'status':'PASS','counts':dict(sorted(counts.items())), 'admissible_local_source_exponents':local,'scope':'Finite exact arithmetic controls; synthetic divisor profiles are not solutions. No actual H2 witness; no proof by finite tests.'},indent=2,sort_keys=True))
