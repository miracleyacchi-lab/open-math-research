from fractions import Fraction
from math import ceil
count=0
for D in range(2,31):
 for t in range(1,D):
  k=min(t,D-t)
  for s in range(1,D+1):
   e=max(2*s,ceil(Fraction(D*s,k)))
   edges=[(i,(i*s+l)%e) for i in range(D) for l in range(s)]
   cols=[0]*e
   for i,j in edges:cols[j]+=1
   assert len(set(edges))==D*s and max(cols)<=k
   a=D+2;p=(t+1)*e-s;q=(D-t+1)*D
   assert a*D*e==D*p+e*q+s*(a-2)
   count+=1
print('degree and cell budgets',count)
for d in range(2,10002):
 a=2*d+2;b=2*d*(2*d+1);c=4*d*(d+1);r=2*d*(2*d+1)*(d+1)
 assert 3<=a<=b<=c<=(a-1)*(b-1) and r*(a+b+c-2)==a*b*c
 assert (a-1)*(b-1)-c==8*d**3+4*d**2-4*d-1
print('perfect critical family',10000)
# Compare exact integer lower-bound formula with weaker harmonic inequality.
count=0
for D in range(2,15):
 for e in range(2,15):
  for s in range(1,e+1):
   for k in range(1,D//2+1):
    for n in (1,D,e,min(D*e,D*s),D*e):
     L=next(l for l in range(min(n,D*s,e*k)+1) if l*D*e>=n*(D-l//s)*(e-l//k))
     assert L>=ceil(1/(Fraction(1,n)+Fraction(1,D*s)+Fraction(1,e*k)))
     count+=1
print('integer capacity vs harmonic bound',count)
