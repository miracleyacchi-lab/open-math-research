"""Exact arithmetic used in the R2=2 parity consequence."""
from fractions import Fraction as F
import json
from math import isqrt, prod
N=38
ell=[(5**x).bit_length()-1 for x in range(N+1)]
T=[F(5**x,2**ell[x]) for x in range(N+1)]
R=[0]*(N+1)
for x in range(1,N+1):
    R[x]=max(1+R[x-w] for w in range(1,x+1) if ell[w]+ell[x-w]==ell[x])
# Independent enumeration of possible floor sums grouped by number of parts.
reach=[{0:{0}}]+[{} for _ in range(N)]
for x in range(1,N+1):
    for w in range(1,x+1):
        for k,vals in reach[x-w].items():
            reach[x].setdefault(k+1,set()).update(ell[w]+v for v in vals)
    assert R[x]==max(k for k,vals in reach[x].items() if ell[x] in vals)
assert T[19]**2<F(4,3)
assert R[20]==2 and ell[20]==46
xs=[x for x in range(20,N+1) if R[x]==2 and T[x]>F(4,3)]
assert xs==[20]
assert F(5,4)/(1-F(1,16)+F(1,512))==F(640,481)<F(4,3)
assert F(5,4)/(1-F(1,2048))<F(4,3)
# Re-establish the old 3-forcing fact, without relying on a report alone.
# If 3 is absent, every ordinary prime is 1 mod3, all leaf h+t are odd.
# Finite rectangle of smooth leaf candidates, with a geometric outside tail.
leaf=[]
for h in range(1,7):
    for t in range(4):
        if (h+t)%2!=1:continue
        p=2**h*5**t-1
        if p>5 and all(p%d for d in range(2,isqrt(p)+1)):
            leaf.append(p)
assert sorted(leaf)==[7,19,31,79,199,499,1999]
S=F(5,128)+F(1,250)
U=prod((F(p+1,p-1) for p in leaf),start=F(1))/(1-S)
assert S<1 and U<F(400,221)
print(json.dumps(dict(no_three_upper=str(U),no_three_tail=str(S),no_three_leaf_labels=sorted(leaf),status='R2_PARITY_EXACT_ARITHMETIC_ACCEPTED',dp_range=N,three_in_binary_candidates=xs,X20_R2=R[20],Y20=ell[20],T20=str(T[20]),T19_squared=str(T[19]**2),half_upper_for_m_ge_4='640/481',R2_table=R[1:]),indent=2,sort_keys=True))
