from math import gcd,lcm
from scan import parms
for n in range(10000):
 t=4*n+3;u=10*t+7;v=20*t+17;s=u*v+1;m=u*(10*u-v);d=s-1
 r,h,k,W,e,Q,A=parms(s,m)
 assert 2*s<=m and m<(2*s-1)*(m-1)
 assert r*(m+d)==s*m*m and h<k<=min(h*h,s-1)
 assert 4<=d-2*e and min(h,k)>=2 and all(x%4==0 for x in (W,A,h-1))
 assert h-1<=A<=2*W
 q=W//4;owner=(A-h+1)//4;non=A//4
 assert 0<=owner<=non<=2*q and k*owner+(s-k)*non==q*k
print('FAMILY_PARAMETER_CHECKS 10000 PASS (integer identities; not a proof by extrapolation)')
