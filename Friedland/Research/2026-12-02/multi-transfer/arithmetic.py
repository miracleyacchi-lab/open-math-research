from base import exp,groups,qraw
from math import ceil
from scan import assignment
# Exact arithmetic checks of the infinite band. No finite extrapolation.
checks=0;nonmultiple=0
for a in range(5,101):
  for b in (4*a*a,4*a*a+1,4*a*a+2,10*a*a,10*a*a+1,10**9+7,10**9+8):
    s=a+b-2
    for v in range((a+1)//2,a+1):
      if (a*b+v)%2:continue
      c=(a*b+v)//2-s;D0=s+c;l=v*c//D0;r=2*c-l;q=s-v+l;t=c-l;k=(q+1)//2
      assert a<=b<=c<=(a-1)*(b-1) and exp(a,b,c)==r
      assert 1<=l<=a-3 and q>0 and qraw(a,b,r,1)==q and qraw(a,b,r,2)<=0
      assert k*l<=t and k<=((a-1)//2)*((b-1)//2)
      checks+=1;nonmultiple+=all(r%m for m in (a,b,c))
print('BAND',checks,'r_nonmultiple_all_axes',nonmultiple)
# General obstruction: perfect, r/c nonintegral, all initial target kernels nonzero.
# Every target must receive one donor; perfect capacities must match exactly.
obs=0;examples=[]
for a in range(4,51):
  for b in range(a,80):
    for c in range(b,min((a-1)*(b-1),3*b)+1):
      r=exp(a,b,c);m,t=divmod(r,c)
      if r*(a+b+c-2)!=a*b*c or not t:continue
      if min(qraw(a,b,r,m),qraw(a,b,r,m+1))<=0:continue
      obs+=1
      assert sorted([qraw(a,b,r,m)]*(c-t)+[qraw(a,b,r,m+1)]*t)!=sorted([m*(m-1)]*(c-t)+[m*(m+1)]*t)
      if len(examples)<5:examples.append((a,b,c,r,m,t,qraw(a,b,r,m),qraw(a,b,r,m+1)))
print('OBSTRUCTION',obs,examples)
