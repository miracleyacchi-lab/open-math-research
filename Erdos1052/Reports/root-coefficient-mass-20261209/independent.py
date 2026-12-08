"""Independent exact controls using pairs of residues and direct factor division."""
from itertools import combinations
from math import gcd, isqrt, prod
from fractions import Fraction as F
import json
pairs=0;cases=0
for e in (41,42,43,50,61,74,100,201):
    for C in range(2,140,2):
        b=next(k for k in range(1,10) if 5**k>=C)
        if e<=4*b:continue
        K=next(k for k in range(1,e+1) if k*k*b>=e)
        E=K*b+e//K+1
        assert 9*E**2<64*e*b
        for w in range(e+1):
            cases+=1
            R=[i*w%e for i in range(K+1)]
            i,j=next((i,j) for i,j in combinations(range(K+1),2) if K*abs(R[i]-R[j])<e)
            u=j-i;d=R[j]-R[i];v=(u*w-d)//e
            m=gcd(5**e+1,C*5**w-1)
            assert u*w==v*e+d
            z=C**u*5**max(d,0)-(-1)**(v%2)*5**max(-d,0)
            assert z!=0 and z%m==0 and abs(z)<5**E
            pairs+=1
# check actual root-leaf congruence independently without factoring huge sources.
leaves=0
for e in range(1,101):
    for w in range(2,18,2):
        p=2*5**w-1
        if pow(5,e,p)==p-1:
            assert pow(2,e,p)==1
            leaves+=1
# scalar aggregation constant and root count inequalities.
assert F(3,2)*F(64,13)**2<F(37)
products=0
for r in range(1,101):
    assert prod(2*i+1 for i in range(1,r+1))**2>=r**r
    products+=1
print(json.dumps({'status':'PASS_OPEN_H2','independent_pairs':pairs,'cases':cases,'leaf_congruences':leaves,'product_controls':products},indent=2,sort_keys=True))
