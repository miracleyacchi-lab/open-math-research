#!/usr/bin/env python3
"""Arithmetic inventory only; not a Lean certificate or the unidentified 27."""
from collections import Counter
from math import isqrt
out=Counter()
for b in range(66,350): # b=65 separately checked
    k=isqrt(4*b-1)+1
    for a in range(3*b//5+1,b+1):
        L=a+b-2
        for E in range(2*b+1,min(3*b,(5*L-1)//4)+1):
            f=E-L
            if f<10 or L>=f*f-2*f:continue
            R=a*b-E
            lo=max(L+5,(R-1)*L//(E+1)+1)
            hi=min((a-1)*(b-1)-1,R*L//E)
            if lo>hi:continue
            tag='b>=203' if b>=203 else '66<=b<203'
            if b>=203:
                B=b-k;h=(E+B-1)//B
                assert h==3
                p=2*k-3
                assert p<a and k<=B//h and (a-1)*k<=(a-p)*(B//h)
            out[tag,'intervals']+=1
            out[tag,'c_values']+=hi-lo+1
for x,y in out.items():print(*x,y,sep='\t')
