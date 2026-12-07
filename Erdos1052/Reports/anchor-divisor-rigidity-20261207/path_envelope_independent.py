#!/usr/bin/env python3
"""Independent primality by trial division; direct path-product evaluation at every terminal."""
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
import json
M=128;cut=8192
count=0
@lru_cache(None)
def prime(n):
 if n<2:return False
 if n%2==0:return n==2
 return all(n%d for d in range(3,isqrt(n)+1,2))
def v2(n):
 h=0
 while n%2==0:h+=1;n//=2
 return h

def eval_bound(path,f,z):
 for p,h in path[::-1]:
  f*=F(p+1,p);z+=h*(f-1)
 return z

def rec(path):
 global count;count+=1
 q=path[-1][0]
 if q>=cut:return eval_bound(path,F(q,q-1),F(2,q-1))
 ans=max(eval_bound(path,F(1),F(0)),eval_bound(path,F(M*q,M*q-2),F(M,8*(M*q-2))))
 for m in range(2,M+1,2):
  r=m*q-1
  if r%3!=1 or not prime(r):continue
  ans=max(ans,rec(path+[(r,v2(m))]))
 return ans
leaves=[];x=2;h=1
while x<=2**20+1:
 y=x
 while y<=2**20+1:
  p=y-1
  if p not in (3,5) and prime(p):leaves.append((p,h))
  y*=5
 x*=2;h+=1
S=F(12311,2**20);rows={}
for p,h in sorted(leaves):
 z=min(F(2*(h+1),p-1),rec([(p,h)]));rows[str(p)]=str(z);S+=z
z11=rec([(3,2),(11,2)])
assert S<F(33,20) and z11<F(129,100) and S+z11<3
print(json.dumps({'rows':rows,'sum_with_tail':str(S),'path_3_11':str(z11),'total':str(S+z11),'visited_prefixes':count,'status':'PASS'},indent=2))
