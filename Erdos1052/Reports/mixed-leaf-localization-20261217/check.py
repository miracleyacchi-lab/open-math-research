from fractions import Fraction as F
from math import isqrt, prod
from functools import lru_cache
T=80;D=5;Z=100000;B=65536
@lru_cache(None)
def prime(n):
 if n<2:return False
 if n%2==0:return n==2
 return all(n%d for d in range(3,isqrt(n)+1,2))
@lru_cache(None)
def sides(k):
 out=[]
 for p in range(2,k+1):
  if k%p==0:
   e=0
   while k%p==0:k//=p;e+=1
   if p not in (2,5):
    if e!=1 or p%3!=1:return None
    out.append(p)
 return tuple(out)
@lru_cache(None)
def cap(z,j=D):
 if j==0 or z>=Z:return F(z+1,z-1)
 best=F(T*z,T*z-2)
 for k in range(2,T,6):
  s=sides(k)
  if s is None or z in s:continue
  y=k*z-1
  if prime(y):best=max(best,cap(y,j-1))
 return F(z+1,z)*best
v=F(T*11,T*11-2)
for k in range(4,T,6):
 s=sides(k)
 if s is None or 11 in s:continue
 y=k*11-1
 if prime(y):v=max(v,cap(y,D-1))
C3=max(F(4,3),F(4,3)*F(24,22),F(4,3)*F(12,11)*v)
P=C3*cap(7)*cap(31)*cap(127)*F(3072,3071)
U=F(7,36);m=5;ls=[]
while 2*m<=B:
 s=2*m
 while s<=B:
  if s%3==2:
   U-=F(2,s)
   if prime(s-1):ls.append(s-1)
  s*=2
 m*=5
v=P*prod(cap(p) for p in ls if p>79)/(1-U)
assert C3==F(358400,240189) and U==F(42293,288000000)
assert v*(1+F(1,2**12))*(1+F(1,5**11))<2
assert v*(1+F(1,2**13))*(1+F(1,5**6))<2
@lru_cache(None)
def coarse(z,j=3):
 if j==0:return F(z+1,z-1)
 return F(z+1,z)*max([F(14*z,14*z-2)]+[coarse(k*z-1,j-1) for k in (2,8) if prime(k*z-1)])
c3=max(F(4,3),F(4,3)*F(24,22),F(4,3)*F(12,11)*max(coarse(43),F(110,108)))
assert c3==F(112,75)
c5=c3*coarse(7)*coarse(31)*coarse(127)*F(3072,3071)
c7=F(16,9)*F(16,15)*F(128,126)*F(3072,3071)
c_no3=F(4,3)*F(16,15)*F(128,126)*F(3072,3071)
assert max(c5,c7,c_no3)<F(99,50)
assert 1-F(99,100)*(1+F(1,1024))*F(1001,1000)>F(1,125)
assert F(2000,1999)<F(1001,1000)
print(C3,U,v,c5,c7,c_no3,'PASS')
