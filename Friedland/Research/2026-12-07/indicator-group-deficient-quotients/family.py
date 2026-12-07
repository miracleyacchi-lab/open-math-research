from math import gcd
from prior import cd
from scan import indicator_parameters,single_rank
checks=0
for a in range(4,41):
 for L in range(3,13):
  for n in (1,2,3,10,100,1000):
   u=a-3;e=L*(a-2);d=(n+1)*e;b=(L-1)*(d+a-2)
   S=a+b-2;D=S+d;r=a*b-D;c=r*S//D;k=r-c
   f=r-k*L;w=k-f;t=d+u;H0=d-e+(L+1)*u
   assert 4<=a<=b<=c<=(a-1)*(b-1) and cd(a*b*c,S+c)==r
   assert u==min(a-3,b-d-1) and t<b-1 and D==L*d+e and e-L*u==L
   assert L+1+n*L<=b and k*D>=r*d and single_rank(n,L,u,L,H0,None)>=d-e
   if f>0:assert w>=f*n
   else:assert r<=k*L
   checks+=1
print('ALL_FAMILY_ARITHMETIC',checks)
for a,L,n in [(5,3,1),(6,4,1),(7,5,2),(10,6,4)]:
 u=a-3;e=L*(a-2);d=(n+1)*e;b=(L-1)*(d+a-2);D=a+b-2+d;r=a*b-D;c=r*(a+b-2)//D
 print((a,b,c,r),'L,n',L,n)
