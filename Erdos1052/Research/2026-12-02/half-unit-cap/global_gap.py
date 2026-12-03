from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
import json
B=10000
sp=list(range(B+2))
for p in range(2,isqrt(B+1)+1):
 if sp[p]==p:
  for q in range(p*p,B+2,p):
   if sp[q]==q:sp[q]=p

def fac(n):
 a={}
 while n>1:
  p=sp[n];a[p]=a.get(p,0)+1;n//=p
 return a

def tail():
 t=0;S=F(0)
 while 2*5**t<=B+1:
  h=1 if t%2==0 else 2
  while 2**h*5**t<=B+1:h+=2
  S+=F(8,3*2**h*5**t);t+=1
 for k in (t,t+1):
  h=1 if k%2==0 else 2
  S+=F(8,3*2**h*5**k)*F(25,24)
 return S

def solve(forbidden,beta=11,fixed=(79,157,313)):
 fixed=set(fixed);forbidden=set(forbidden);cl={};leaves=[];op={};K=F(B+2,B)
 for p in range(3,B+1,2):
  if sp[p]!=p or p==5 or p in fixed or p in forbidden or (p not in (3,beta) and p%3!=1):continue
  f=fac(p+1);f.pop(2);f.pop(5,0)
  if any(k!=1 or q not in cl for q,k in f.items()):continue
  m=0;v=F(p+1,p);S={p}
  for q in f:
   a,z,Q=cl[q]
   if m&a:break
   m|=a;v*=z;S|=Q
  else:
   if not f:m=1<<len(leaves);leaves.append(p)
   cl[p]=(m,v,S)
   w=v*K;key=(m,beta in S)
   if key not in op or op[key][0]<w:op[key]=(w,p)
 bybit=[[ (m,b,w,p) for (m,b),(w,p) in op.items() if m>>i&1] for i in range(len(leaves))]
 @lru_cache(None)
 def dp(mask,need):
  if not mask:return (F(0) if need else F(1),())
  i=(mask&-mask).bit_length()-1
  best=dp(mask^(1<<i),need)
  for m,b,w,p in bybit[i]:
   if m&mask!=m:continue
   val,roots=dp(mask^m,need and not b)
   if w*val>best[0]:best=w*val,roots+(p,)
  return best
 val,roots=dp((1<<len(leaves))-1,beta is not None)
 U=val*prod((F(p+1,p) for p in fixed),start=F(1))/(1-tail())
 return {'forbidden':sorted(forbidden),'leaves':leaves,'vertices':len(cl),'options':len(op),'states':dp.cache_info().currsize,'roots':roots,'U':str(U)}
if __name__=='__main__':
 rows=[solve(s) for s in [[13],[13,37],[13,61],[13,37,61],[13,37,61,73,103]]]
 print(json.dumps(rows,indent=2))
