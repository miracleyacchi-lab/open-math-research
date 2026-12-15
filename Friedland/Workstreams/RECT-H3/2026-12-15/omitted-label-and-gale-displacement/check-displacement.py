#!/usr/bin/env python3
"""Integer checks of supporting identities, not proof of generic displacement or H3."""
from collections import Counter

def partitions(n,m,lo=1):
 if n==0:
  yield ()
 else:
  for v in range(lo,min(n,m)+1):
   for q in partitions(n-v,m,v):
    yield (v,*q)

checks=Counter()
for d in range(1,30):
 for a in range(d+1):
  for b in range(d-a+1):
   for t in range(a+1):
    assert (a-t)*(d-t)+t*b>=a*b
    checks["zero_block_strata"]+=1
for c in range(3,24):
 for h in range(3,24):
  r=c+h
  for d in range(1,min(c,h)):
   K=(c-d)*(h-d)
   old=r-2
   new=max(1,min(d+1,r-K-1))
   assert 1<=new<=d+1
   if K>r-3:
    assert new==1
   if d>=4 and K>r-3: checks["maximal_beyond_d3"]+=1
   checks["numeric_bounds"]+=1
for N in range(30,10_030):
 a,b,c=5,2*N,2*N+2
 L=a+b-2
 r=(a*b*c+L+c-1)//(L+c)
 E=a*b-r
 t=max(t for t in range(1,a) if t*(L-t+1)<=E)
 Y=E-t*L
 J=(t+1)*L-E
 q,rho=divmod(L,J)
 assert 4<=a<=b<c<(a-1)*(b-1)
 assert c<L and b>4*a and t==2 and r==5*N-1
 assert Y==N-5 and J==N+8 and q==1 and J-rho==13
 assert J-rho>(q+1)*t*(t-1)
 checks["aspect_gate_exterior_family"]+=1
print(dict(checks))
