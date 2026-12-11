from fractions import Fraction as F
from sympy import factorint
counts=[0,0,0,0]
for s in range(3,100):
    for m in range(2,15):
        r=m*s-1
        assert F(s+1,s)*F(r+1,r-1)<=F(s+1,s-1)
        assert F(1,s)+F(2,r-1)<=F(2,s-1)
        counts[0]+=1
for p in range(3,2000,2):
    f=factorint(p+1); g=factorint((p+1)//2)
    d=len(f)-(2 in f); k=len(g)
    assert d<=k<=d+1
    counts[1]+=1
for Q in range(3,40):
    for d in range(1,9):
        assert 2*Q**d-2>=Q**d
        counts[2]+=1
for q in range(3,100,2):
    for k in range(1,40):
        assert F(1,2*q*k-2)<=F(1,q*k)
        counts[3]+=1
print('path, support, mass, incidence:',counts)
