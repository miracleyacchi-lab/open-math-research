"""Arithmetic cross-check of the CENTERED partition, not a rank check.
No Hall route, split packet, or mask search is rerun.
"""
from math import isqrt
from collections import Counter
counts = Counter()
pairs = 0
for a in range(25,48):
 for b in range(a,4*a):
  pairs += 1
  L=a+b-2
  T=(isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
  assert 5<=T<=L-7
  assert T*(T+a+3)<=2*(a-7)*L<(T+1)*(T+a+4)
  for s in range(5,L-5):
   c=L+s; E=a*b*L//(L+c)
   assert b<c<(a-1)*(b-1) and E>3*b
   u=(L+1-isqrt((L+1)**2-4*E))//2
   f=lambda k:k*(L-k+1)
   if f(u)>E:u-=1
   assert 1<=u<a and f(u)<=E<f(u+1)
   counts[(('Q' if s<=T else 'not-Q'),('canonical' if E<=u*L else 'negative'))]+=1
assert sum(counts.values())==sum((21*a*a-75*a)//2 for a in range(25,48))
for (q,p),n in sorted(counts.items()):print(q,p,n)
print('owner-width pairs',pairs,'total formats',sum(counts.values()))
