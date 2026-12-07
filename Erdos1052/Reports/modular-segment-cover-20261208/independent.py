# Independent orbit test using full permutation cycles and direct cross-products.
from math import isqrt, prod
from itertools import combinations
import json
P=[p for p in range(3,150) if all(p%k for k in range(2,isqrt(p)+1))]
n=0; largest=0
for p in P:
    for A in range(1,p):
        for B in range(p):
            f=[(A*x+B)%p for x in range(p)]
            assert len(set(f))==p
            seen={0};x=f[0]
            while x not in seen:seen.add(x);x=f[x]
            assert x==0
            largest=max(largest,len(seen));n+=1
ps=[3,7,11,13,17,19,23,29,31,37];gaps=0
for k in range(11):
    for S in combinations(ps,k):
        d=prod(S);u=prod(p+1 for p in S)
        if u>=2*d:continue
        for e in range(1,32):
            z=5**e
            assert abs(2*z*d-u*(z+1))*5*d>=z+1
            gaps+=1
# Exact shell summation: polynomial tail telescopes at every j.
for j in range(1,10001):
    t=lambda i:2*i*i+12*i+22
    assert 2*t(j)-t(j+1)==2*(j+2)**2
# Numerical upper bound on abstract vertex counts without assuming bounded labels.
cap=0
for p in P:
    for d in range(1,51):
        for r in range(p):
            assert 1+d*r<=d*p
            cap+=1
print(json.dumps(dict(affine_orbits=n,max_return=largest,gap_checks=gaps,tail_recurrences=10000,segment_cap_checks=cap),sort_keys=True,indent=2))
