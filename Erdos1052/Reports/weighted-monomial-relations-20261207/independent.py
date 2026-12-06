# Independent exact integer checks; no import of the main audit.
from itertools import product
from math import prod, gcd
from random import Random
import json
rng=Random(1207)
result={'group_profiles':0,'group_positive_gap':0,'general_polynomial_private_min':0,
        'weighted_ratio':0,'weighted_boundary':0}
for a,b,c,d in product(range(1,11),range(11),range(11),range(1,11)):
    s=a+b+c+d
    gap=min(a,d,(b+c)//2)
    v1=max(a,c+2*d); v2=max(d,2*a+b)
    assert v1<=s-gap or v2<=s-gap
    result['group_profiles']+=1
    result['group_positive_gap']+=gap>0
# General polynomial, integer coefficients, unique minimum in one coordinate.
for _ in range(4000):
    r=rng.randint(2,6); p=rng.sample([11,13,17,19,23,29,31,37,41,43,47,53],r)
    H=[rng.randint(1,15) for _ in p]
    k=rng.randrange(r); w=rng.randint(0,3)
    V=[]
    for j in range(rng.randint(2,7)):
        v=[rng.randint(0,4) for _ in p];v[k]=w if j==0 else w+rng.randint(1,3);V.append(v)
    cs=[rng.choice([-5,-3,-2,1,2,3,5]) for _ in V]
    weights=[sum(h*e for h,e in zip(H,v)) for v in V]; M=max(weights)
    z=sum(c*2**(M-h)*prod(q**e for q,e in zip(p,v)) for c,h,v in zip(cs,weights,V))
    assert z%(p[k]**w)==0
    assert (z//p[k]**w)%p[k]!=0
    result['general_polynomial_private_min']+=1
# Ratio numerator and denominator using prime disjointness and cancellation.
for _ in range(3000):
    r=rng.randint(2,5); p=rng.sample([11,13,17,19,23,29,31],r)
    H=[rng.randint(1,20) for _ in p];k=[rng.randint(-5,5) for _ in p]
    t=rng.randint(min(k),max(k)); l=[max(0,v-t) for v in k]; rr=[max(0,t-v) for v in k]
    a=sum(x*y for x,y in zip(H,l));b=sum(x*y for x,y in zip(H,rr))
    num=prod(x**y for x,y in zip(p,l))*2**max(b-a,0)
    den=prod(x**y for x,y in zip(p,rr))*2**max(a-b,0)
    assert gcd(num,den)==1
    assert (num*den)&-(num*den)==2**abs(a-b)
    assert a+b==2*max(a,b)-abs(a-b)
    result['weighted_ratio']+=1
for m in range(1,201):
    vals=[max(25*m,0),max(18*m,3*m),max(12*m,7*m),max(6*m,11*m),max(0,15*m)]
    assert min(vals)==11*m
    result['weighted_boundary']+=1
print(json.dumps(result,sort_keys=True))
