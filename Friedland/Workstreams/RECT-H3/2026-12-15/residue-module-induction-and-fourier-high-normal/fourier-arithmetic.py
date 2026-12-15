from fractions import Fraction as F
from math import gcd
checks=0
for s in list(range(1,101))+[200,1000,10000]:
 for extra in (0,2*s,64*s,10**6*s):
  a=2*s+3
  low=100*(s+1)**3
  b=low+(4-low)%(2*s)+extra
  c=(2*s+1)*b//2+s*s
  L=a+b-2
  r=(a*b*c+L+c-1)//(L+c)
  E=a*b-r
  assert 4<=a<=b<c<(a-1)*(b-1)
  assert r==(2*s+1)*b-2*s and E-L==b-1 and L<E<2*L-2
  J=2*s+2
  k,t=divmod(c-J,J*s)
  assert t%s==0
  us=[1+(k+1)*s]*(t//s)+[1+k*s]*(J-t//s)
  assert len(us)==J and sum(us)==c
  ns=[2*u-s for u in us]
  assert sum(ns)==r
  for n,u in zip(ns,us):
   h=n-u
   assert s<=u<n<=b and gcd(n,u)==1 and abs(F(n)-F(r,J))<2*s
   assert b*s-n<=(2*s-1)*(h-s+1)
  checks+=1
print('Fourier arithmetic checks:',checks)
print('PASS: no tangent-rank test')
