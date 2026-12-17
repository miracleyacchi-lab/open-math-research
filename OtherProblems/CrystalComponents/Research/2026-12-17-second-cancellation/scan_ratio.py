#!/usr/bin/env python3
"""Complete scan of p<=B*q, i>=4, dependent shifted square classes.
Uses p>d*q^2/25 for q>=36 and the prior strict norm bound."""
from verify import N,sf_split
from math import isqrt
from collections import Counter
from time import monotonic
import argparse

def scan(B):
    assert B>=2
    stats=Counter();qcap=max(36,25*B)
    for q in range(5,qcap):
        d,s=sf_split(q-4);stats['q_values']+=1
        if q>=36 and d*q>=25*B:continue
        rmax=isqrt((B*q-4)//d)
        for r in range(s+1,rmax+1):
            p=4+d*r*r
            if q>=36 and 25*p<=d*q*q:continue
            stats['parameter_pairs']+=1
            upper=(11664*p**12*q**9-1)//d**8
            # Monotone two-pointer intersection, exact. Both sequences stop at upper.
            a,b=0,1;i=1
            c,e=0,1;j=1
            while i<4:a,b=b,(p-2)*b-a+1;i+=1
            while j<5:c,e=e,(q-2)*e-c+1;j+=1
            while True:
                k,l=2*b-1,2*e-1
                n,m=p*k*(k+1),q*l*(l+1)
                if n>upper or m>upper:break
                stats['comparisons']+=1
                if n==m:
                    assert j>i
                    raise AssertionError(('COLLISION',p,q,i,j))
                if n<m:a,b=b,(p-2)*b-a+1;i+=1
                else:c,e=e,(q-2)*e-c+1;j+=1
    return stats

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--ratio',type=int,default=1000);B=ap.parse_args().ratio
    start=monotonic();print(dict(B=B,**scan(B),hits=0),flush=True)
    print('PASS seconds',round(monotonic()-start,3))
