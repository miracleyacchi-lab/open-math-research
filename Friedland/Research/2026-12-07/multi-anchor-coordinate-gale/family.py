from general import flowbound
from math import gcd
count=0;flows=0
for M in range(2,32):
 p=M+2
 for t in range(1,11):
  a=p*(1+M*t)
  # choose three explicit valid offsets including the largest where M>2
  J=(a-p)//max(1,M-2)
  for j in {1,2,max(1,J//2),J}:
   if j<=0 or (M-2)*j>a-p:continue
   b=a+2*j;S=a+b-2;d=M*S//2;D=S+d;r=a*b-D;c=2*r//p
   assert M*S%2==0 and r%p==0 and r*(S+c)==a*b*c
   assert a<=b<=c<=(a-1)*(b-1) and r>=b
   assert (M-1)*(b-1)<d<M*(b-1)
   low=M*j;high=a-p-(M-2)*j
   assert low+high==b-p and high>=0
   assert M*high+(M-2)*low==M*(a-p)
   assert (a-p)%M==0
   assert high+(M-2)*j==a-p
   count+=1
   if b<=250:
    assert flowbound(a,b,d,p,M,p)==0;flows+=1
print('general family exact arithmetic checks',count,'independent integer flow checks',flows)
