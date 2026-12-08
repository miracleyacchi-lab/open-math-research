#!/usr/bin/env python3
"""Independent cross-multiplication audit, no imports from audit.py."""
from math import prod
from fractions import Fraction
from random import Random
import json
r=Random(507)
threshold=small=large=tail=0
for z in list(range(1000))+[r.randrange(10**9) for _ in range(5000)]:
    l=(z+15).bit_length(); k=2*l+6; u=z+k
    assert 4*((u+3)**2+4)<2**k
    threshold+=1
for h in range(11):
  for w in range(8):
    n=2**h*5**w; m=min(2**h,5**w)
    for d in range(1,18,2):
      R=(n//2+d)|1
      if R%5==0 or not R<=n<2*R: continue
      for beta,charge in [(2,h),(5,w)]:
        for e in range(max(1,charge),max(1,charge)+14):
          b=beta**e; D=2*b*R-(b+1)*n
          if D<=0:continue
          assert D%(beta**charge)==0
          assert 4*R*D>=m*(b+1)
          if b>=4*R:
            assert 2*D>b+1; large+=1
          else:
            assert b+1<=4*R; small+=1
for u in range(1,301):
    # Exact partial sum of a polynomial-geometric majorant, and exact remainder.
    N=u+80
    prefix=sum((Fraction((j+2)**2,2**(j+2)) for j in range(u,N)),Fraction(0))
    remainder=Fraction(N*N+6*N+11,2**(N+1))
    assert prefix+remainder==Fraction(u*u+6*u+11,2**(u+1))
    tail+=1
print(json.dumps(dict(threshold=threshold,small=small,large=large,tail_identity=tail),sort_keys=True,indent=2))
