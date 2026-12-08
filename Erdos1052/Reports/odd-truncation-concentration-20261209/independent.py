#!/usr/bin/env python3
from fractions import Fraction as Q
from math import prod,lcm,factorial
from itertools import combinations,product
import json
# Independent direct subset enumeration, no elementary-symmetric recurrence.
profiles=checks=0
for n in range(6):
    for ns in product(range(3),repeat=n):
        zs=[Q(v,17+2*i) for i,v in enumerate(ns)]
        p=prod(1-v for v in zs)
        if p<=Q(1,2):continue
        z=1-p
        for eps in (Q(1,37),Q(1,2**40)):
            d=(z+eps)/p;vs=[d]+[-v for v in zs];ds=[v.denominator for v in vs]
            assert prod(1+v for v in vs)==1+eps
            for k in range(1,n+3,2):
                coeff=sum((prod(c) for j in range(1,k+1) for c in combinations(vs,j)),Q(0))
                ek=sum((prod(c) for c in combinations(zs,k)),Q(0))
                D=lcm(*(prod(c) for c in combinations(ds,min(k,len(ds)))))
                assert D%coeff.denominator==0 and 1<=D*coeff
                assert eps<=coeff<=eps+d*ek<=eps+(z+eps)*z**k/(factorial(k)*p**(k+1))
                checks+=1
            profiles+=1
thresholds=0
for d in range(20001):
    u=d+2*(d+15).bit_length()+6 # ceil(log2(d+16))
    assert 2**(u-d)>2*(u*u+6*u+11)
    thresholds+=1
print(json.dumps(dict(profiles=profiles,odd_order_checks=checks,thresholds=thresholds,H2_witnesses=0),sort_keys=True,indent=2))
