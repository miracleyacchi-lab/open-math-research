#!/usr/bin/env python3
from fractions import Fraction as F
from math import gcd, comb
import json
# Exact diagonal Euler-coordinate recurrence for formal two-vertex chains.
chains=0; coords=0
for h in (2,3,4,5,8):
    N=130;b=[0]*(N+1);c=[0]*(N+1);b[0]=1
    for j in range(1,N+1):
        b[j]=(b[j-h] if j>=h else 0)+(b[j-h-1] if j>=h+1 else 0)
        v=(h*b[j-h] if j>=h else 0)+((h+1)*b[j-h-1] if j>=h+1 else 0)
        s=sum(d*c[d] for d in range(1,j) if j%d==0)
        assert (v-s)%j==0;c[j]=(v-s)//j;assert c[j]>=0
    for k in range(1,16,2):
        d=(k+2)*(h+1)+k*h
        if d<=N:assert c[d]>=(k+1)//2;coords+=1
    chains+=1
steps=0;targets=0
for X in range(1,33):
    Y=(5**X).bit_length()-1;R=F(2**Y,5**X)
    h=2
    while 1-F(3,2**(h+1))<=R:h+=1
    for S in (R,R/(1-F(3,2**(h+1)))):
        assert F(1,2)<S<1 and S.denominator%5==0
        P=F(1)
        for j in range(1,129):
            f=1-F(1,2**j);c=0
            while P*f>=S:P*=f;c+=1
            assert c<=2 and P>=S>P*f
            if j==1:assert c==0
            steps+=1
        targets+=1
print(json.dumps(dict(chains=chains,coordinates=coords,targets=targets,greedy_steps=steps),sort_keys=True))
