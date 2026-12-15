from fractions import Fraction as F
from math import factorial
assert F(49,1000)**40*(10**4)**40 > (10**8)**3*factorial(40)
assert F(45,100)*200*F(94,100)*F(11,10)>F(22,10)*41*F(1003,1000)
assert F(201,100)*F(208,1000)*F(949,1000)+F(206,1000)**2/4<F(41,100)
assert 1-(F(502,1000)+F(1013,1000)*F(2,5))*F(9,10)-F(1,10**8)>F(18,100)
assert F(1003,1000)/F(8,10)*(F(12,10)*F(2,100)+50)<64
assert F(1003,1000)/F(8,10)*(F(12,10)*F(2,5)+F(5,2))<64
print("exact wide-first-layer endpoints: PASS")
rows=0
for eps in (F(1,2),F(1,5),F(1,10),F(1,20),F(1,100),F(1,1000)):
 C=(1000*eps.denominator+eps.numerator-1)//eps.numerator
 X=10**6*C*C
 assert F(102,100)*(C+1)/X+F(C*C,4*X)<F(396,1000)
 assert 1+F(2,X)<F(1,1)/(1-eps)
 assert F(1,X) < eps/12
 if eps<=F(1,10):
  assert (1-eps)*(1+10*eps)**2>(1+eps)*(1+2*eps)**3
 for scale in (1,2,4,9):
  a=10*X*scale; b=a*X
  L=a+b-2
  for c in (2*b,b*6//5,a*b//3,a*b*2//5,(a-1)*(b-1)-2):
   assert a<=b<c<(a-1)*(b-1)
   E=a*b*L//(L+c)
   Q=F(E,L)
   if Q>=2 and Q*b<=(1-eps)*a*a:
    assert F(L,c)<F(2,X)
    assert F(L,c-L)<=Q/a*(1+F(6,X))
    rows+=1
print("exact higher-layer endpoint admissions:",rows)
# An unbounded ray for the new sufficient cutoff, outside the old coefficient 5/3.
for n in (10**16,10**17,10**18):
 a,b,c=100*n,3000*n*n,120000*n*n*n
 L=a+b-2; E=a*b*L//(L+c)
 assert a<=b<c<(a-1)*(b-1) and 2*L<E<3*L-6
 assert F(a*c,b*b)==F(4,3) and F(b,a)>=10**6*(10**4)**2
 assert E*b*10<=9*a*a*L
print("higher-layer ray arithmetic: PASS; no tangent matrices tested")
assert F(19,100)*F(20,100) > F(42,1000)*F(895,1000)
assert F(45,100)*F(19,100)*600*F(124,100)>F(150,100)*41*F(100001,100000)
assert F(21,100)**40*10**(10*(40-9))>factorial(40)**3 # cube the degree-40 inequality
assert F(405,1000)*F(1,1000)+F(402,1000)**2/4<F(42,1000)
print("effective higher-frame rational endpoints: PASS")
