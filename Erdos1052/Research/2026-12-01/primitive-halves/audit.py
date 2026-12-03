"""Exact regression of signed primitive half identities; not an H2 proof."""
from fractions import Fraction
from math import gcd, prod
from collections import Counter
import json


def divs(n):
    return [d for d in range(1,n+1) if n%d==0]

def prime_factors(n):
    out=[]
    d=2
    while d*d<=n:
        while n%d==0: out.append(d); n//=d
        d+=1
    if n>1: out.append(n)
    return out

def mu(n):
    f=prime_factors(n)
    return 0 if len(f)!=len(set(f)) else (-1)**len(f)

def chi(n):
    assert n%2
    return 1 if n%8 in (1,7) else -1

def A(f,eps):
    return 2**f+eps*2**((f+1)//2)+1

def half_mobius(d,eps):
    return prod((Fraction(A(f,eps*chi(d//f)))**mu(d//f) for f in divs(d)),start=Fraction(1))

def phi_eval(d,b,scale):
    return prod((Fraction(b**(scale*f)+1)**mu(d//f) for f in divs(d)),start=Fraction(1))

def v5(n):
    k=0
    while n%5==0: n//=5;k+=1
    return k

def run():
    # Independent triangular construction from signed divisibility, no Mobius.
    halves={}; packet2={}; packet4={}; counts=Counter(); small=[]
    for d in range(1,1000,2):
        ds=divs(d); ph=d*prod((Fraction(p-1,p) for p in set(prime_factors(d))),start=Fraction(1)); assert ph.denominator==1; ph=int(ph)
        for eps in (-1,1):
            num=A(d,eps); den=prod(halves[f,eps*chi(d//f)] for f in ds[:-1]); h,r=divmod(num,den); assert r==0 and h>0
            h2=half_mobius(d,eps); assert h2==h
            # Exact universal size bounds used in the proof.
            assert 10*h>2**ph and h<10*2**ph
            assert d<5 or h>1
            halves[d,eps]=h
            assert v5(h)==int(eps==chi(d) and (d==1 or set(prime_factors(d))=={5}))
            counts['signed_halves']+=1
            for f in ds:
                assert A(d,eps)%A(f,eps*chi(d//f))==0
                counts['sign_divisibility']+=1
        u,v=halves[d,-1],halves[d,1]; assert gcd(u,v)==1
        for scale,pk in ((1,packet2),(2,packet4)):
            num=2**(scale*d)+1; den=prod(pk[f] for f in ds[:-1]); val,r=divmod(num,den); assert r==0 and val>1
            assert val==phi_eval(d,2,scale); pk[d]=val; counts['cyclotomic_packets']+=1
        assert u*v==packet4[d]
        if d<=15: small.append(dict(d=d,minus=u,plus=v))
        if d>1 and mu(d)!=0:
            q=packet2[d]; fs=prime_factors(d); k=len(fs); k3=sum(p%4==3 for p in fs)
            assert q%8==3
            expected=1 if k3<k or k>=3 else 3 if k==1 else 4
            assert q%5==expected
            counts['squarefree_congruences']+=1
    # Arbitrary squarefree prime residue patterns, independent product of factors
    # modulo 5 vs the closed formula. No claim that the corresponding a exists.
    for k in range(1,11):
        for mask in range(1<<k):
            ex=1
            for subset in range(1<<k):
                odd=(subset&mask).bit_count()%2
                term=4 if odd else 3
                exponent=(-1)**(k-subset.bit_count())
                ex=ex*pow(term,exponent,5)%5
            c=mask.bit_count(); expected=1 if c<k or k>=3 else 3 if k==1 else 4
            assert ex==expected
            counts['residue_pattern_checks']+=1
    return dict(status='PRIMITIVE_HALVES_EXACT_REGRESSIONS_ACCEPTED',counts=counts,small=small)

if __name__=='__main__': print(json.dumps(run(),indent=2,sort_keys=True))
