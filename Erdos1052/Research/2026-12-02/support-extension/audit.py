#!/usr/bin/env python3
"""Exact integer regressions for the support-extension theorem (not a search proof)."""
import json
from fractions import Fraction as F
from math import gcd, prod, isqrt


def val(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def factor(n):
    out = []
    p = 2
    while p*p <= n:
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        if k: out.append((p,k))
        p = 3 if p == 2 else p+2
    if n > 1: out.append((n,1))
    return out


def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]


def cyclo_values(n):
    # Evaluate X^m-1=prod_{d|m} Phi_d(X) at X=2.
    C = {}
    for m in range(1,n+1):
        denom = prod(C[d] for d in divisors(m) if d<m)
        v = (1<<m)-1
        assert v%denom==0
        C[m]=v//denom
    return C


def binary_controls(limit):
    good=[]
    for a in range(1,limit+1):
        source=(1<<a)+1
        supplied=set(); stack=[]
        def supply(n):
            for p,k in factor(n):
                if p in (2,5): continue
                if k!=1 or p in supplied: return False
                supplied.add(p);stack.append(p)
            return True
        if not supply(source): continue
        ok=True
        while stack:
            p=stack.pop()
            if not supply(p+1):ok=False;break
        if not ok:continue
        H=sum(val(p+1,2) for p in supplied)
        T=sum(val(p+1,5) for p in supplied)
        X=val(source,5)+T;Y=a-H
        ratio=prod((F(p+1,p) for p in supplied),start=F(1))
        if not (X>0 and Y>0 and 1 < F(source,1<<a)*ratio < 2):continue
        assert 2**Y<5**X<2**(Y+1)
        assert F(source,1<<a)*ratio==F(5**X,2**Y)
        good.append((a,X,Y,frozenset(supplied),ratio))
    return good


def roots(S):
    children={q for p in S for q in S if (p+1)%q==0}
    return S-children


def main():
    C=cyclo_values(384)
    gchecks=qchecks=proper_factors=0
    for a in range(1,193):
        for b in range(1,193):
            g=gcd(a,b)
            B=gcd((1<<a)+1,(1<<b)+1)
            want=(1<<g)+1 if a//g%2 and b//g%2 else 1
            assert B==want
            gchecks+=1
        dy=2**val(a,2);odd=a//dy
        for d in divisors(odd):
            g=dy*d
            if g==a:continue
            packets=[C[2*dy*t] for t in divisors(odd) if d%t]
            quotient=((1<<a)+1)//((1<<g)+1)
            assert quotient==prod(packets) and all(p>1 for p in packets)
            # A quotient with more than one cyclotomic packet is composite.
            expected=(len(factor(odd))==1 and a//g==factor(odd)[0][0])
            assert (len(packets)==1)==expected
            proper_factors+=len(packets)>1
            qchecks+=1
    mersenne=0
    for k in range(3,129):
        # Test all exponents j >= 2 for exact integer powers by binary root extraction.
        N=(1<<k)-1
        for j in range(2,k+1):
            lo,hi=1,1<<(1+(k+j-1)//j)
            while hi-lo>1:
                m=(lo+hi)//2
                if m**j<=N:lo=m
                else:hi=m
            assert lo**j!=N
            mersenne+=1
    blocks=0;nodes=0;composite_exponents=0
    for b in (1,2,4,8,16,32,64):
        x=1<<b
        for r in range(5,38,2):
            for m in range(1,13):
                q=r+2*m;u=2*b*m
                Pr=(x**r+1)//(x+1);Pq=(x**q+1)//(x+1)
                H=([b+1]+[1]*(b-1))*m
                assert sum(H)==u
                suffix=[];s=0
                for h in reversed(H):suffix.append(s);s+=h
                K=((1<<u)-1)//(x+1)
                assert K==sum(1<<v for v in suffix)
                assert len(set(suffix))==len(suffix)
                assert set(suffix)=={2*b*i+j for i in range(m) for j in range(b)}
                p=Pr
                for i,h in enumerate(H,1):
                    p=(1<<h)*p-1;nodes+=1
                    if i%b==0:
                        exponent=r+2*(i//b)
                        assert p==(x**exponent+1)//(x+1)
                        fs=factor(exponent)
                        if len(fs)>1 or fs[0][1]>1:
                            d=fs[0][0]
                            sub=(x**d+1)//(x+1)
                            assert 1<sub<p and p%sub==0
                            composite_exponents+=1
                assert p==Pq
                blocks+=1
    good=binary_controls(40)
    subsets=0;gaps=0;pair_checks=0;close_inclusions=[];equal_X_pairs=[]
    for a,X,Y,D,FD in good:
        D=sorted(D)
        for mask in range(1<<len(D)):
            S=frozenset(p for i,p in enumerate(D) if mask>>i&1)
            if len(S)==len(D):continue
            if any(q not in S for p in S for q in D if (p+1)%q==0):continue
            H=sum(val(p+1,2) for p in S);T=sum(val(p+1,5) for p in S)
            RS=prod(roots(S));B=1<<(Y+H)
            FS=prod((F(p+1,p) for p in S),start=F(1))
            A=F(5**(X-T)*RS,B)
            assert A==F(5**X,2**Y)/FS and A.denominator==B
            extra=sorted(set(D)-S);r=len(extra)
            assert r>0
            prefix=F(1);P=1
            for p in extra:
                gap=A-prefix
                assert gap>=F(1,B*P)
                assert p < (2*r+3)*B*P
                prefix*=F(p+1,p);P*=p;gaps+=1
            assert A-prefix==prefix*F(1,1<<a)
            assert (1<<(a-1))<B*P<B*((2*r+3)*B)**((1<<r)-1)
            subsets+=1
    for a1,X,Y,D1,F1 in good:
        for a2,X2,Y2,D2,F2 in good:
            if not(a2>a1 and X==X2):continue
            pair_checks+=1
            assert Y==Y2
            C0=D1&D2;R=D1-C0;S=D2-C0
            assert S
            H=sum(val(p+1,2) for p in C0)
            assert H+Y<=a1
            assert F2/F1==F((1<<a1)+1,1<<a1)/F((1<<a2)+1,1<<a2)
            equal_X_pairs.append([a1,a2,len(S),len(R)])
            if D1<D2 and a1<a2<2*a1 and a1>=6:
                close_inclusions.append([a1,a2])
    assert all(len(row)==2 for row in close_inclusions)
    print(json.dumps({'gcd_identity_checks':gchecks,'prime_quotient_packet_checks':qchecks,'explicit_nonprime_quotients':proper_factors,'mersenne_nonpower_regressions':mersenne,'block_cases':blocks,'block_vertices':nodes,'composite_intermediate_exponent_certificates':composite_exponents,'local_binary_controls':[{'a':a,'X':X,'Y':Y,'ordinary':sorted(D)} for a,X,Y,D,_ in good],'downward_closed_cut_checks':subsets,'rational_gap_checks':gaps,'equal_X_pair_checks':pair_checks,'equal_X_pairs':equal_X_pairs,'close_inclusions_in_small_local_controls':close_inclusions},indent=2))
if __name__=='__main__':main()
