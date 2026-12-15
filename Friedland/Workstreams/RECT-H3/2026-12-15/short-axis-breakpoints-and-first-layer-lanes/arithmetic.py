from fractions import Fraction as F
from math import ceil
from random import Random
from math import gcd

fam=0
for d in range(20,1200):
    a,b,c,r=20,3*d-17,42*d-256,56*d-341
    L=a+b-2;E=a*b-r;s=r*L-c*E
    assert a<=b<c<(a-1)*(b-1) and (L,d,E,s)==(3*d+1,d,4*d+1,15*d-85)
    assert 0<=s<L+c and gcd(r,c)==1 and 2*c-r==2*(r-c)-1
    assert (E-L)==d and 1<=L//d-1<=a-2 and L%d==1
    fam+=1
half=0
for a in range(4,51):
  for b in range(a,4*a+1):
    for c in range(b+1,min((a-1)*(b-1),a+3*b),1):
      L=a+b-2;r=ceil(F(a*b*c,L+c));E=a*b-r;gg=gcd(r,c)
      if c//gg!=2:continue
      T=r//gg
      assert 3<=T<=a-1 and E>=a*(T-1)
      assert E<=F(T*L,2)<=(T-1)*(a+b-T)
      half+=1
rng=Random(260)
sup=0
for _ in range(4000):
    a=rng.randrange(100,1500)
    b=rng.randrange(a*a,min(a**3,8*a*a))
    d=rng.randrange(1,b-a+1)
    tau=F(d,a*a);beta=F(b,a*a)
    Q=1+tau/beta
    assert Q*tau/Q==tau
    assert tau+tau*tau/(beta*Q)==tau*(2-1/Q)
    sup+=1
print(dict(nonreciprocal_identities=fam,half_integral_arithmetic=half,projection_identities=sup,additional_tangent_rank_certificates=0))
