#!/usr/bin/env python3
"""Finite coverage diagnostic; grid theorems do not use this script."""
from collections import Counter
dct=Counter()
first=None
for a in range(4,25):
    for b in range(a,151):
        L=a+b-2
        for c in range(b+1,(a-1)*(b-1)):
            R=(a*b*c+L+c-1)//(L+c)
            E=a*b-R
            d=E-L
            if d<2 or R<=c: continue
            w=(R-1)//(R-c)
            u=max(3,w+2-a)
            u+=int(u==a)
            if u+(d-1)*w>b: continue
            dct['mixed_formula']+=1
            old=(E%d==0 and E//d>=a+2 and E//d!=2*a-1)
            if old: dct['also_old_equal_pencil']+=1
            if E%d:
                dct['nondivisible_by_d']+=1
                if d==2: dct['nondivisible_d2']+=1
for k,v in sorted(dct.items()): print(k,v)
