#!/usr/bin/env python3
"""Exact complete bounded-D scan for i>=3; proofs in PROOF.md."""
import argparse
from collections import Counter
from math import gcd, isqrt

def t(p,i):
    a,b=0,1
    for _ in range(1,i): a,b=b,(p-2)*b-a+1
    return b

def N(p,i):
    b=t(p,i)
    return 2*p*b*(2*b-1)

def check(D,p,i,k,s):
    if k%D or k>=2*D*D*p*(p-1):return
    s['first_rows']+=1
    n=p*k*(k+1)
    qmin=max(4,k//(2*D*D*p)+1)
    for q in range(qmin,p):
        if N(q,i+1)>n: break
        s['q_candidates']+=1
        if k*gcd(p,q)**2>=2*D*D*p*q or n%q:continue
        s['divisible_candidates']+=1
        z=1+4*(n//q);a=isqrt(z)
        if a*a!=z or a%2==0:continue
        l=(a-1)//2
        if l<=k or l%2==0 or gcd(k,l)!=D:continue
        s['balanced_candidates']+=1
        target=(l+1)//2
        a,b=0,1;j=1
        while b<target:
            a,b=b,(q-2)*b-a+1;j+=1
        if b==target:raise AssertionError(('COLLISION',D,p,q,i,j))

def scan(Dmax):
    s=Counter()
    for D in range(1,Dmax+1,2):
        # i=3; D | k implies (2p-3)^2 = 3 mod D.
        if any((a*a-3)%D==0 for a in range(D)):
            for p in range(5,128*D**7):
                k=2*(p-1)*(p-2)-1
                check(D,p,3,k,s)
        else:s['i3_residue_excluded_D']+=1
        # i>=4; p<4D^2, and the upper bound on k limits every index.
        for p in range(5,4*D*D):
            a,b=t(p,3),t(p,4);i=4
            while (k:=2*b-1)<2*D*D*p*(p-1):
                check(D,p,i,k,s)
                a,b=b,(p-2)*b-a+1;i+=1
        s['D_values']+=1
    return s

def diagnostics():
    count=0
    for p in range(5,1001):
        assert t(p,3)==(p-1)*(p-2)
        assert t(p,4)==(p-1)**2*(p-3)+1
        assert 2*t(p,4)-1>2*p*(p-1)
        assert 2*(2*t(p,4)-1)>p**3
        assert N(p,3)<4*p**5
        if p>=6: assert 2*t(p,3)-1>=p*p
        count+=1
    for q in range(4,1001):
        assert 2048*N(q,4)>=81*q**7
        if q>=6:
            assert q*t(q,4)>(q+2)*t(q+2,3)
            assert 2**15*N(q,9)>=q**17
        count+=1
    for p,q in ((5,4),(6,4),(6,5),(7,5)):
        j=4
        while N(q,j)<N(p,3):j+=1
        assert N(q,j)!=N(p,3)
        count+=1
    return count

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-D',type=int,default=9);a=ap.parse_args()
    assert a.max_D>=1
    s=scan(a.max_D)
    print('max_D='+str(a.max_D))
    for k in ('D_values','i3_residue_excluded_D','first_rows','q_candidates','divisible_candidates','balanced_candidates'):print(k+'='+str(s[k]))
    print('inequality_diagnostics='+str(diagnostics()))
    print('collisions=0\nPASS')
