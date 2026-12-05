from itertools import product
from math import prod
import json

# Independent ordered enumeration (including repetitions) of the same small domain.
base={s*(1<<h)*5**w for s,h,w in product((-1,1),range(7),range(3))}
values=sorted({x for x in base|{x+y for x in base for y in base} if x>0})
linear=sorted([d,a,(2**a+1)//d] for d in (3,5) for a in range(1,20) if (2**a+1)%d==0 and (2**a+1)//d in values)
marker=sorted([a,j,(2**a+1)//(6*j-1)] for a in range(4,25,4) for j in values if j%2==1 and (2**a+1)%(6*j-1)==0 and (2**a+1)//(6*j-1) in values)
# A second cut audit enumerates all distinct values of low inputs with at most two terms.
checks=0
for b,K in product(range(1,5),range(3)):
    C=6*5**(2*K);N=8;B=(N*C).bit_length();H=2*b+B+1
    low={s*(1<<h)*5**w for s,h,w in product((-1,1),range(b+1),range(K+1))}
    # exactly all low sums with <=2 terms, including the empty sum
    low=low|{0}|{x+y for x in low for y in low}
    for j,r in product(low,repeat=2):
        z=(6*j-1)*r-1
        assert abs(z)<2**H
        if j%2:assert z!=0
        # adding any high multiple cannot change the residue of the low expression
        for u,v in ((1,-1),(-1,1)):
            assert ((6*(j+u*2**H)-1)*(r+v*2**H)-1-z)%2**H==0
        checks+=1
with open('verification.json') as f:ref=json.load(f)
assert len(values)==ref['positive_values']
assert sorted(ref['linear_hits'])==linear
assert sorted(ref['marker_hits'])==marker
assert sum(j%2 for j in values)*len(values)==ref['marker_pairs']
print(json.dumps({'positive_values':len(values),'linear_hits':linear,'marker_hits':marker,'marker_pairs':ref['marker_pairs'],'independent_cut_checks':checks,'match':True},sort_keys=True,indent=2))
