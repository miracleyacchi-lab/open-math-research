#!/usr/bin/env python3
"""Independent full-set tree closure and iterative exact knapsack (X=24)."""
from fractions import Fraction as F
from math import isqrt, prod
import json
B=4096; H=49; banned={3,5,7,79,157,313}; A=F(B+2,B+1)
def prime(p): return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def val(n,p):
 h=0
 while n%p==0:h+=1;n//=p
 return h,n
def factor(n):
 out=[]; d=2
 while d*d<=n:
  while n%d==0:out.append(d);n//=d
  d+=1
 if n>1:out.append(n)
 return out
allowed=[p for p in range(3,B+1) if p%3==1 and p not in banned and prime(p)]
closed={}; leaves={}; opts=[]
for p in allowed:
 h,n=val(p+1,2); _,n=val(n,5); children=factor(n)
 if len(set(children))!=len(children) or any(q not in closed for q in children):continue
 S={p}; L=set();ok=True
 for q in children:
  sq,lq=closed[q]
  if S&sq:ok=False;break
  S|=sq;L|=lq
 if not ok:continue
 if not children:L.add(p)
 closed[p]=(S,L)
 h=sum(val(q+1,2)[0] for q in S)
 f=prod(F(q+1,q) for q in S)
 opts.append((p,frozenset(L),h,f/A**h))
# Independent root-by-root 0/1 packing, no recursive choice of least leaf.
dp={(frozenset(),0):(F(1),())}; updates=0
for p,L,h,v in opts:
 old=list(dp.items())
 for (ls,c),(z,rs) in old:
  if ls&L or c+h>H:continue
  updates+=1;k=(ls|L,c+h);w=z*v
  if k not in dp or w>dp[k][0]:dp[k]=(w,rs+(p,))
maxv,roots=max(dp.values(),key=lambda x:x[0]); upper=maxv*A**H
# Opposite summation order for smooth leaf tail: sum over h first.
G=F(0);u=2
while u<=B+1:
 v=1
 while u*v<=B+1:v*=5
 G+=F(5,4*u*v);u*=2
G+=F(5,2*u)
L=sorted(p for p,(S,L) in closed.items() if len(S)==1)
cap2=prod(F(p+1,p-1) for p in L)/(1-2*G)
X=24;Y=(5**X).bit_length()-1;Z=F(5**X,2**Y);r2=3*Z/4;r5=F(313,160)/Z;eta=F(1,2**19)
assert Y==55 and H==Y-6
assert cap2<(1-eta)*r2
assert upper<r5*F(5**41,5**41+1)
print(json.dumps(dict(cutoff=B,budget=H,trees=len(opts),leaves=L,dp_states=len(dp),updates=updates,roots=roots,cap2=str(cap2),upper=str(upper),required_r2=str(r2),required_r5=str(r5),result='X24_HIGH_DYADIC_EXCLUDED'),sort_keys=True,indent=2))
