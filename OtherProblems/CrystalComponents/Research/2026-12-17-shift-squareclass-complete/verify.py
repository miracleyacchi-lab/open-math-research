#!/usr/bin/env python3
"""Complete shifted-dependent branch, given the norm bound of the preceding paper.
All decisions use exact integers. See PROOF.md for exhaustive reduction.
"""
from math import isqrt
from collections import Counter
from time import monotonic

C=11664

def N(x,i):
    a,b=0,1
    for _ in range(1,i):a,b=b,(x-2)*b-a+1
    k=2*b-1
    return x*k*(k+1)

def seq(x, upper):
    a,b=0,1;i=1
    while True:
        k=2*b-1;n=x*k*(k+1)
        if n>upper:return
        yield i,n
        a,b=b,(x-2)*b-a+1;i+=1

def sf_split(n):
    for r in range(isqrt(n),0,-1):
        if n%(r*r)==0:return n//(r*r),r
    raise AssertionError(n)

def ceilroot(n):
    z=isqrt(n);return z+(z*z<n)

def min_r(d,s):
    return max(s+1,ceilroot((124+d-1)//d)) # 4+d*r^2>=128

def check_r(d,s,i,j,n,lo,hi,S):
    if lo>hi:return
    S['nonempty_intervals']+=1
    # Monotone binary search. Endpoint tests are included in counts.
    while lo<=hi:
        r=(lo+hi)//2;p=4+d*r*r
        v=N(p,i);S['binary_evaluations']+=1
        if v==n:raise AssertionError(('COLLISION',p,4+d*s*s,i,j,d,r,s))
        if v<n:lo=r+1
        else:hi=r-1

def small_p():
    S=Counter()
    for p in range(6,128):
        d,r=sf_split(p-4)
        for s in range(1,r):
            q=4+d*s*s;S['parameter_pairs']+=1
            cap=(C*p**12*q**9-1)//d**8
            rows={n:i for i,n in seq(p,cap) if i>=2}
            S['first_rows']+=len(rows)
            if not rows:continue
            for j,n in seq(q,max(rows)):
                if j<3:continue
                S['second_comparisons']+=1
                if n in rows and j>rows[n]:raise AssertionError(('COLLISION',p,q,rows[n],j))
    print('p<128',dict(S),flush=True)
    return S

def big_q():
    S=Counter();bounds={}
    for i in range(2,12):
        R=16*i-4;C0=R*R
        # For q>=28, p<C0*q. At q=28 the first forbidden j is
        # also forbidden for all larger q, by monotonicity of the ratio.
        J=i+1
        while 2*28*25**(2*J-2)<4*(C0*28)**(2*i-1):J+=1
        J-=1;bounds[i]=J
        for d in range(1,8*J):
            if sf_split(d)!=(d,1):continue
            for s in range(1,(8*J-1)//d+1):
                q=4+d*s*s
                if q<28:continue
                S['q_index_rows']+=1
                rlo=min_r(d,s);rhi=R*s-1
                if rlo>rhi:continue
                nlo=N(4+d*rlo*rlo,i);nhi=N(4+d*rhi*rhi,i)
                jlo=max(i+1,d*s//8+1)
                for j,n in seq(q,nhi):
                    if j<jlo or n<nlo:continue
                    assert j<=J,(i,j,q,J)
                    S['index_candidates']+=1
                    check_r(d,s,i,j,n,rlo,rhi,S)
    print('q>=28 J caps',bounds,flush=True)
    print('p>=128 q>=28',dict(S),flush=True)
    return S

def small_q():
    S=Counter()
    # Distances of theta(q)=sqrt(q^3/(q-4))-(q+2) from all integers exceed 1/16.
    for q in range(5,28):
        k=isqrt(q**3//(q-4))
        assert (16*k+1)**2*(q-4)<256*q**3<(16*(k+1)-1)**2*(q-4)
        d,s=sf_split(q-4);rlo=min_r(d,s)
        # i<=11 since p>=128. For j<12 no ratio bound is needed.
        for j in range(3,12):
            n=N(q,j)
            # N_2(p)>2p^3. A safe loose upper bound is p<=n.
            # Binary search p through r, using integer cube root by binary search.
            lo,hi=0,1<<((n.bit_length()+2)//3)
            while lo<hi:
                z=(lo+hi+1)//2
                if 2*z**3<n:lo=z
                else:hi=z-1
            if lo<128:continue
            rhi=isqrt((lo-4)//d)
            for i in range(2,min(11,j-1)+1):
                S['small_j_candidates']+=1
                check_r(d,s,i,j,n,rlo,rhi,S)
        # For j>=12, r/s<32(8i-2), independent of j.
        for i in range(2,12):
            rhi=32*(8*i-2)*s-1
            if rlo>rhi:continue
            nlo=N(4+d*rlo*rlo,i);nhi=N(4+d*rhi*rhi,i)
            for j,n in seq(q,nhi):
                if j<max(12,i+1) or n<nlo:continue
                S['large_j_candidates']+=1
                check_r(d,s,i,j,n,rlo,rhi,S)
    print('p>=128 q<28',dict(S),flush=True)
    return S

if __name__=='__main__':
    start=monotonic()
    # Norm bound + growth excludes i>=12 at p>=128.
    assert 2*128*(128-66)>C
    # Bound |4(F_j-F_infty)|<1/32 for 5<=q<=27 and j>=12.
    from fractions import Fraction
    assert Fraction(4*69,28*2**11)+Fraction(8,2**12)<Fraction(1,32)
    small_p();big_q();small_q()
    print('ALL PASS; shifted square-class branch has no collisions.',flush=True)
    print('elapsed seconds',round(monotonic()-start,3),flush=True)
