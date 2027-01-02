"""Finite checks for the signed divisor blocks, not the universal proof."""
from fractions import Fraction as F
from math import prod
if not __debug__:
    raise RuntimeError("assertions required")

def chi(n):
    return 1 if n%8 in (1,7) else -1

def z(n,s):
    return (1<<n)+s*(1<<((n+1)//2))+1

def blocks(factors):
    H={(1,1):1}
    for p in factors:
        H.update({(d*p,-mu):1 for d,mu in list(H)})
    return list(H)

def test(m,primes):
    ds=[d for d in range(1,m+1,2) if m%d==0]
    vals={}
    for d in ds:
        b=prod(p for p in primes if d%p==0)
        hs=blocks([p for p in primes if d%p==0])
        E=sum(mu*(d//u) for u,mu in hs)
        for s in (-1,1):
            P=prod(F(z(d//u,s*chi(u)))**mu for u,mu in hs)
            assert P.denominator==1 and (P>1 or d==1)
            vals[d,s]=P
            if d>1:
                assert P%5
                h=d//b
                mu=dict(hs)[b]
                if h==1 and s*chi(b)==1:
                    assert F(999,1000)<P/(1<<E)/F(5,2)**mu<F(1001,1000)
                if h>1 and s*chi(b)==mu:
                    assert 1<P/(1<<E)<F(1001,1000)
    for s in (-1,1):
        assert prod(vals[d,s*chi(m//d)] for d in ds)==z(m,s)
    print(m,len(ds),"OK")

if __name__=="__main__":
    assert F(5,4)*F(487,488)<F(5,4)*F(999,1000)
    for m,ps in [(29,[29]),(41,[41]),(29**2,[29]),(29*31,[29,31]),
                 (29**3,[29]),(29**2*31,[29,31]),(29*31*37,[29,31,37])]:
        test(m,ps)
