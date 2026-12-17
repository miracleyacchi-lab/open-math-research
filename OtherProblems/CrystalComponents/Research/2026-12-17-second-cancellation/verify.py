#!/usr/bin/env python3
"""Exact scan of the dependent shifted-square-class region i>=9.
Completeness follows from PROOF.md. All decisions are integer-only.
"""
from math import isqrt
from collections import Counter
from time import monotonic

C=11664
PCAP=14000
QCAP=133000000

# Integer root, including large integers. Binary search is entirely exact.
def iroot(n,e):
    if n<0 or e<1: raise ValueError
    lo,hi=0,1<<((n.bit_length()+e-1)//e)
    while lo<hi:
        m=(lo+hi+1)//2
        if m**e<=n:lo=m
        else:hi=m-1
    return lo

def N(x,i):
    a,b=0,1
    for _ in range(1,i):a,b=b,(x-2)*b-a+1
    k=2*b-1
    return x*k*(k+1)

def sf_split(n):
    # largest square divisor via a descending exact divisor search
    for r in range(isqrt(n),0,-1):
        if n%(r*r)==0:
            return n//(r*r),r
    raise AssertionError(n)

def q_rows(q,first,upper):
    a,b=0,1;j=1
    while True:
        k=2*b-1;n=q*k*(k+1)
        if n>upper: return
        if j>=first:yield j,n
        a,b=b,(q-2)*b-a+1;j+=1

def small_p():
    stats=Counter()
    for p in range(5,PCAP):
        d,r=sf_split(p-4)
        stats['p_values']+=1
        for s in range(1,r):
            q=4+d*s*s
            stats['shift_pairs']+=1
            rhs=C*p**12*q**9
            # Strict norm inequality N*d**8 < rhs.
            upper=(rhs-1)//d**8
            lower=N(p,9)
            if lower>upper: continue
            rows={}
            a,b=0,1;i=1
            while True:
                k=2*b-1;n=p*k*(k+1)
                if n>upper:break
                if i>=9:rows[n]=i;stats['first_rows']+=1
                a,b=b,(p-2)*b-a+1;i+=1
            if not rows:continue
            for j,n in q_rows(q,10,max(rows)):
                if n<lower:continue
                stats['second_comparisons']+=1
                if n in rows and j>rows[n]:
                    raise AssertionError(('COLLISION',p,q,rows[n],j))
    print('small p',dict(stats),flush=True)
    return stats

def large_p():
    stats=Counter()
    # For p>=14000, only i=9 is possible; q>=36 and d in {1,2,3,5}.
    # q<133000000 from the j<=16 / j>=17 dichotomy.
    for d in (1,2,3,5):
        for s in range(1,isqrt((QCAP-5)//d)+1):
            q=4+d*s*s
            if q<36:continue
            stats['q_values']+=1
            if d**13*q>=C*25**5:continue
            # Lower p strictly greater than d*q^2/25; upper p^5*d^8 < C*q^9.
            plo=max(PCAP,q+1,(d*q*q)//25+1)
            phi=iroot((C*q**9-1)//d**8,5)
            if plo>phi:continue
            # p=4+d*r^2, r>s. Exact rounding of lower and upper roots.
            rlo=max(s+1,isqrt(max(0,(plo-5)//d))+1)
            rhi=isqrt((phi-4)//d)
            if rlo>rhi:continue
            assert 4+d*rlo*rlo>=plo and 4+d*rhi*rhi<=phi
            assert rlo==s+1 or 4+d*(rlo-1)**2<plo
            stats['nonempty_p_intervals']+=1
            lower=N(4+d*rlo*rlo,9)
            upper=N(4+d*rhi*rhi,9)
            # Exact tests only. For j>=17 and q>=192 the upper bound on q is stricter.
            for j,n in q_rows(q,10,upper):
                if n<lower:continue
                if j<=16 and d**17*q**3>=4*25**17:continue
                if j>=17 and q>=192 and d**136*q**12>=4**5*C**17:continue
                stats['index_pairs_in_range']+=1
                lo,hi=rlo,rhi
                while lo<=hi:
                    r=(lo+hi)//2;p=4+d*r*r
                    value=N(p,9);stats['binary_evaluations']+=1
                    if value==n:raise AssertionError(('COLLISION',p,q,9,j))
                    if value<n:lo=r+1
                    else:hi=r-1
    print('large p',dict(stats),flush=True)
    return stats

if __name__=='__main__':
    start=monotonic()
    assert PCAP**5>C*C*25**9
    assert 4000**5>C*35**9
    assert 36*6**13>C*25**5
    assert QCAP**3>4*25**17
    assert 1030000**12>4**5*C**17
    print('exact constants PASS',flush=True)
    small_p();large_p()
    print('ALL PASS seconds',round(monotonic()-start,3),flush=True)
