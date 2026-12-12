from fractions import Fraction as F
from math import prod, factorial, gcd
import json
counts=dict(base_profiles=0,quotient_profiles=0,regular_profiles=0,exceptional_profiles=0,factorial_controls=0,convex_integer_controls=0)
def local(beta,g,N,base,D,z):
    alpha=F(D)*F(beta)**(-z)
    ff=alpha/(1+F(1,beta**g)) if base else alpha*(1+F(1,beta**g))/(1+F(1,beta**N))
    if not 1<=ff<2:return
    assert alpha!=1
    if base:
        counts['base_profiles']+=1
        assert alpha>1 and alpha-1>F(1,D)
        if beta**g>=2*D:
            assert ff-1>F(1,3*D);counts['regular_profiles']+=1
        else:
            assert D>F(beta**g,2)
            if g==1:counts['exceptional_profiles']+=1
    else:
        counts['quotient_profiles']+=1
        if alpha>1:
            assert ff-1>F(1,D);counts['regular_profiles']+=1
        else:
            assert D>beta**g
            if g==1:counts['exceptional_profiles']+=1
for beta in (2,3,5,7,11,13,17,19):
    for g in range(1,9):
        for D in range(2,160):
            if gcd(beta,D)!=1:continue
            for z in range(-1,9):
                if g&(g-1)==0:local(beta,g,g,True,D,z)
                for t in (3,5,7):local(beta,g,g*t,False,D,z)
for B in range(1,101):
    assert factorial(B)*11**B>(4*B)**B
    counts['factorial_controls']+=1
for r in range(51):
    for m in range(51):
        j=r+m
        if not j:continue
        assert r**r*m**m*17**j>=j**j*6**r*11**m
        counts['convex_integer_controls']+=1
assert F(1,8)+F(1,256)<F(1,7)
print(json.dumps(counts,sort_keys=True))
