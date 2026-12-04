#!/usr/bin/env python3
from fractions import Fraction as F
import json

def prime(n):
    if n<2:return False
    d=2
    while d*d<=n:
        if n%d==0:return False
        d+=1
    return True

def ll(h):
    if not prime(h):return False
    if h==2:return True
    M=(1<<h)-1;s=4
    for _ in range(h-2):s=(s*s-2)%M
    return s==0

def main():
    counts={'upper':0,'early_lower':0,'odd_boundary_lower':0,'factor':0}
    for h in range(13,502,2):
        x=F(1,2**(h-1));A=1+x+x*x/2
        low=1-x**3/2;high=1+x**3/2+x**6/8
        for j in range(5,h-1):
            y=F(1,2**(h+j))
            assert A*(1-x+y)*(1-y)<low
            counts['upper']+=1
            if j<=h-5:
                assert A*(1-x+3*y/4)*(1-2*y/3)>high
                counts['early_lower']+=1
            if j%2 and j<=h-4:
                assert A*(1-x+3*y/4)*(1-y/3)>high
                counts['odd_boundary_lower']+=1
    for h in range(61,10001,60):
        z=1<<(h-1);v=1<<((h-1)//5)
        p=z*z-z+1;f=v*v-v+1
        assert 1<f<p and p%f==0
        counts['factor']+=1
    # Negative certificate only for a bounded set of denominators, not t.
    # LL is exact for prime exponents; report only proper explicit divisors of p_i.
    candidates=[]
    for h in range(61,3001,60):
        if not ll(h):continue
        d=2*h-1
        possible=[u for u in range(h+6,d+1,2) if ll(u)]
        first_witness=None
        for i in range(1,min(h-2,100)+1):
            p=(1<<(h+i))-(1<<(i+1))+1
            for r in range(3,10000,2):
                if p%r==0 and r<p:
                    first_witness=[i,r];break
            if first_witness:break
        viable=[]
        for u in possible:
            j=h-3 if u==d else u-h-1
            if j<5 or j>h-3:continue
            if first_witness and j>=first_witness[0]:continue
            viable.append([u,j])
        candidates.append({'h':h,'d':d,'first_found_composite':first_witness,'mersenne_exponents':possible,'not_excluded':viable,'prior_first_five_already_excluded':bool(first_witness and first_witness[0]<=5)})
    return {'exact_checks':counts,'denominator_controls':candidates,'scope':'Finite regression and negative denominator certificates only; no actual H2 solutions or universal exponent cap.'}
if __name__=='__main__':print(json.dumps(main(),indent=2))
