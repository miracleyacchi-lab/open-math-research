from fractions import Fraction as F
from itertools import combinations
from math import prod
from functools import cache
import json
@cache
def possible(n):
 if n<3 or n==5 or n%2==0:return False
 for p in (3,5,7,11,13,17,19,23,29,31,37,41):
  if n%p==0:return n==p
 d=n-1;s=0
 while d%2==0:d//=2;s+=1
 for a in (2,3,5,7,11,13,17):
  x=pow(a,d,n)
  if x in (1,n-1):continue
  for _ in range(s-1):
   x=x*x%n
   if x==n-1:break
  else:return False
 return True
Q=2*5**27-1;A=F(5**81+1,5**81);V=F(Q+1,Q-1)
def check(X,Y,forbidden,removed_factor=A*V):
 T=F(2**(Y+1),5**X);L=T/removed_factor;K=Y-1;seen=0;surv=[];capmax=0
 def rec(R,P,f):
  nonlocal seen,capmax
  seen+=1
  if f>=T:return
  if f>=L:
   surv.append(P);return
  r=K-len(P)
  if r<=0:return
  ub=r*L/(L-f);B=ub.numerator//ub.denominator;capmax=max(capmax,B)
  lo=P[-1] if P else 1
  if B<=lo:return
  for k in range(len(R)+1):
   for J in combinations(R,k):
    a=prod(J);p=2*a-1
    while p<=lo:p=2*p+1
    while p<=B:
     if p not in forbidden and possible(p):rec(tuple(sorted((set(R)-set(J))|{p})),P+(p,),f*F(p+1,p))
     p=2*p+1
 rec((),(),F(1));return {'X':X,'Y':Y,'nodes':seen,'capmax':capmax,'survivors':surv}
if __name__=='__main__':
 R=[check(3,6,{3,7,11,13,19,37,109,5}),check(4,9,{7,19,151,199,397,2113,5})]
 print(json.dumps(R));assert all(not r['survivors'] for r in R)
