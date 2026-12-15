"""Finite reduction for ALL critical budgets at a fixed ratio; test a=5 n=2."""
from math import gcd
from fractions import Fraction
from general import normalized
from cover import types

def ceil(x):return -((-x.numerator)//x.denominator)
def interval(a,n,v,u,s):
 T=n*v+u;m=(a-n)*v-u
 # Q>0; L >= 2a-2; c>L; c<(a-1)(b-1)
 lo=max(1,ceil(Fraction(m*(2*a-2)-a*v*(a-2)+s,T*v)),
   (a*v*(a-2)-s)//((m-T)*v)+1,
   ((a-1)*(m*(a-1)-a*v*(a-2)+s))//(v*((a-1)*T-m))+1)
 A=m*s-a*v*v;B=a*v*(a-2)-s;hi=None
 if A>0:hi=(B-1)//A
 elif A==0:
  if B<=0:return
 else:lo=max(lo,(-B)//(-A)+1)
 if hi is not None and hi<lo:return
 return lo,hi
def shape(a,n,v,u,s,Q):
 T=n*v+u;m=(a-n)*v-u
 N=T*v*Q+a*v*(a-2)-s
 if N%m:return
 L=N//m;b=L-a+2;c=v*Q;R=T*Q;E=a*b-R
 if not(a<=b<c<(a-1)*(b-1) and c>L and R==(a*b*c+L+c-1)//(L+c)):return
 assert T*L-v*E==s and R//c==n
 return b,c,L,E
def progressions(a,n,v,u):
 T=n*v+u;m=(a-n)*v-u;g=gcd(m,T);P=m//g
 cap=ceil(max(Fraction(a*v*v+a*v*(a-2),m+1),Fraction(a*v*v,m)))-1
 for s in range(cap+1):
  ints=interval(a,n,v,u,s)
  if not ints:continue
  lo,hi=ints
  for z in range(1,P+1):
   if (T*v*z+a*v*(a-2)-s)%m:continue
   Q=z+max(0,(lo-z+P-1)//P)*P
   for j in range(a):
    Q0=Q+j*P
    if hi is not None and Q0>hi:continue
    assert shape(a,n,v,u,s,Q0)
    yield s,j,Q0,a*P,hi

def tryactual(a,n,v,u,s,Q,seed):
 b,c,L,E=shape(a,n,v,u,s,Q)
 for i,M in enumerate(types(v,u,Q,False)):
  for j in range(3):
   z=normalized(a,n,v,u,b,M,seed+10*i+j)
   if z:
    assert sum(z)==v*E
    print('ACTUAL',v,u,s,Q,b,c,M,seed+10*i+j,z,'PASS',flush=True);break
  else:return False,(b,c,M)
 return True,None
def run(v,u):
 a=5;n=2;m=3*v-u;T=2*v+u;count=0;fail=[];basecount=0
 for s,j,Q,P,hi in progressions(a,n,v,u):
  if hi is not None: # verify all finite members (typically one); could lift too, but exact direct
   for Q0 in range(Q,hi+1,P):
    ok,why=tryactual(a,n,v,u,s,Q0,590000000+v*1000000+u*100000+s*1000+j*100)
    if not ok:print('FAIL finite',v,u,s,j,Q0,why,flush=True);fail.append((s,j,Q0))
   count+=1;continue
  if Q<a:
   ok,why=tryactual(a,n,v,u,s,Q,590000000+v*1000000+u*100000+s*1000+j*100)
   if not ok:print('FAIL first',v,u,s,j,Q,why,flush=True);fail.append((s,j,Q))
   Q+=P
  b,c,L,E=shape(a,n,v,u,s,Q)
  for i,M in enumerate(types(v,u,Q,True)):
   # virtual base reduce width by av, M by m
   for r in range((b-1)%(a*v)+1,b+1,a*v):
    N=tuple(x-(b-r)//(a*v)*m for x in M)
    if any(x<y or x>=r for x,y in zip(N,[v-u]*2+[u]*3)):continue
    seed=591000000+v*10000000+u*1000000+s*10000+j*100+i*10
    for t in range(2):
     z=normalized(a,n,v,u,r,N,seed+t)
     if z:
      assert sum(z)==v*(a*r-sum(N))
      print('BASE',v,u,s,j,Q,b,r,N,seed+t,z,'PASS',flush=True);basecount+=1;break
    if z:break
   else:print('FAIL base',v,u,s,j,Q,M,flush=True);fail.append((s,j,Q,i))
  count+=1
 print('SURPLUS RATIO',v,u,'progressions',count,'base blocks',basecount,'unresolved',fail,flush=True)
if __name__=='__main__':
 import sys
 for v,u in [(5,2),(7,2),(7,3),(8,3),(9,2),(9,4)]:
  if v<=int(sys.argv[1]):run(v,u)
