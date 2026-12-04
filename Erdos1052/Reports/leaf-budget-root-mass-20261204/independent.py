from itertools import product
from math import isqrt
import json
G=list(product(range(1,5),repeat=2)); subsets=weights=mass=0
for mask in range(1<<len(G)):
    P=[x for i,x in enumerate(G) if mask>>i&1]; m=len(P)
    V=sum(x for x,y in P); W=sum(y for x,y in P)
    assert 2*m**3<=9*V*W; subsets+=1
    for a in (0,1):
        s=sum(x[a] for x in P); b=4
        assert m*m+b*m<=2*b*s; weights+=1
for n in range(64,1025):
    for r in range(1,33):
        for K in (16,64):
            B=n//(K*r)
            if B<r: continue
            if K==16:
                d=n-5-7*B
                assert d>0 and d*d>2*n*r*B
            else:
                d=n-21*B
                assert d>0 and d*d>18*n*r*B
            mass+=1
print(json.dumps(dict(exhaustive_pair_subsets=subsets,coordinate_packing_checks=weights,integer_mass_contradictions=mass),sort_keys=True))
