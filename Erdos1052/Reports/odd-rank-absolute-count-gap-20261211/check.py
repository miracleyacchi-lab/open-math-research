#!/usr/bin/env python3
"""Exact all-size odd-e rank-gap arithmetic. Prior forced cores and root exclusion
are inputs, not re-proved by this regression. No UPN witnesses are claimed."""
from math import isqrt, prod
from fractions import Fraction as F
from functools import lru_cache
import sys

H,W=32,20
SCREEN=10_000
B=1_000_000
# To identify the first required low candidates it suffices to scan to 40,000.
SCAN=40_000
BASE={7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}
BRANCH1951={823,1459,2503,2539,997,1993,1249,1279,1999,4999,5119,8191,2917,2557,5077,5113}

def sieve(n):
    a=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if a[p]==p:
            for x in range(p*p,n+1,p):
                if a[x]==x:a[x]=p
    return a

def trial(n):
    out=[];p=2
    while p*p<=n:
        if n%p==0:
            k=0
            while n%p==0:n//=p;k+=1
            out.append((p,k))
        p+=1 if p==2 else 2
    if n>1:out.append((n,1))
    return out

def capstr(x,scale=10**15):
    return (x.numerator*scale+x.denominator-1)//x.denominator

def main(independent=False):
    spf=sieve(SCAN+1)
    def fac(n):
        if independent:return trial(n)
        out=[]
        while n>1:
            p=spf[n];k=0
            while n%p==0:n//=p;k+=1
            out.append((p,k))
        return out
    primes=[p for p in range(2,SCREEN) if (trial(p)==[(p,1)] if independent else spf[p]==p)]
    # All p>3 with no ordinary children have p=2^h*5^w-1, h+w odd.
    leaves=[]
    for h in range(1,H+1):
        for w in range(W+1):
            if (h+w)%2!=1:continue
            p=2**h*5**w-1
            if p<7:continue
            if any(p!=q and p%q==0 for q in primes):continue
            leaves.append(p)
    assert len(leaves)==len(set(leaves))==99
    # For any omitted pair, 1/p < 2/(2^h*5^w). Ignore parity in tails.
    eta=2*(F(5,4*2**H)+F(1,4*5**W))
    L=prod(F(p+1,p) for p in leaves)/(1-eta)
    print('leaf_cap_scaled',capstr(L),'screen_survivors',len(leaves))
    target=F(3,2)/(1+F(1,2**38))/(1+F(1,5**41))
    for r,extra,Imax in ((487,6,17),(1951,8,29)):
        core=BASE|{r}
        locks={7:13,13:103,19:37,37:73,31:61,61:r,79:157,157:313,199:397}
        if r==1951:
            core|=BRANCH1951
            locks.update({103:823,73:1459,313:2503,127:2539,499:997,997:1993,1459:2917,1279:2557,2557:5113,2539:5077})
        banned=1951 if r==487 else 487
        assert all(fac(p)==[(p,1)] and p%3==1 for p in core)
        I0=sorted(p for p in core if any(q not in (2,5) for q,k in fac(p+1)))
        for q,p in locks.items():
            assert q in core and p in core and (p+1)%q==0
        assert len(I0)==(9 if r==487 else 19)
        @lru_cache(None)
        def tree(p):
            if p==banned or p%3!=1:return None
            seen={p}
            for q,k in fac(p+1):
                if q in (2,5):continue
                if k!=1 or (q in locks and locks[q]!=p):return None
                t=tree(q)
                if t is None or seen.intersection(t):return None
                seen.update(t)
            return frozenset(seen)
        # Necessary local validity only; overlapping different candidate trees
        # is deliberately allowed in this upper bound.
        candidates=[]
        for p in range(7,SCAN+1,6):
            if p in core or fac(p)!=[(p,1)]:continue
            if all(q in (2,5) for q,k in fac(p+1)):continue
            if tree(p) is not None:candidates.append(p)
        assert len(candidates)>=extra
        expected=[823,997,1459,1993,2503,2539] if r==487 else [12703,15607,15991,16381,20023,24979,31981,39019]
        assert candidates[:extra]==expected
        # I <= Imax and two distinct binary nonleaf true roots > B.
        assert Imax==len(I0)+extra+2
        C=prod(F(p+1,p) for p in I0)
        U0=C*L*prod(F(p+1,p) for p in expected)
        U=U0*F(B+1,B)**2
        assert U<target
        # At minimal rank (I=Imax+1), three nonleaf source roots are impossible.
        U3=U*F(B+1,B)
        assert U3<target
        # Unconditional low-internal count: all high paths, with no I bound.
        b=27; cutoff=2**b; w0=0
        while 5**(w0+1)<=cutoff+1:w0+=1
        z=F(2*b*(w0+1),cutoff-1)+4*(F(2*(w0+1),cutoff)+F(5,4*5**(w0+1)))
        Uall=U0/(1-z)
        assert Uall<target
        print('branch',r,'three_root_cap_scaled',capstr(U3),'unrestricted_high_cap_scaled',capstr(Uall),'low_extra_min',extra+1,'cutoff',cutoff)
        # rank = ordinary nonleaf count + 2 active sources + leaf affine rank 2.
        assert fac(3+1)==[(2,2)] and fac(7+1)==[(2,3)] and fac(19+1)==[(2,2),(5,1)]
        print('branch',r,'core_nonleaf',len(I0),'eligible_under_scan',len(candidates),'first',expected,'cap_scaled',capstr(U),'gap_lower_scaled',((target-U)*10**15).numerator//((target-U)*10**15).denominator,'rank_min',Imax+5)
    print('PASS: exact rational upper bounds; conditional on prior certified core and source-root facts')
if __name__=='__main__':main('--trial' in sys.argv)
