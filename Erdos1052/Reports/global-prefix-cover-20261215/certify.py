#!/usr/bin/env python3
"""Exact global-cap certificates; run twice with --independent --reverse."""
import sys
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from cover import closure_table
B=int(sys.argv[1]) if len(sys.argv)>1 else 1000000
raw=closure_table(B,1 if '--independent' in sys.argv else 0)
fixed=set().union(*(raw[r][1] for r in (3,313)))
required=set().union(*(raw[r][1] for r in (103,73,487,127,397,997)))
edges={q:p for p in required|fixed for q in raw[p][0]}
free={p:(ch,t) for p,(ch,t) in raw.items() if not t&fixed and all(q not in t or s in t for q,s in edges.items())}
leaves=sorted(set().union(*(set(l for l in t if not raw[l][0]) for ch,t in free.values())),reverse='--reverse' in sys.argv)
ids={l:1<<i for i,l in enumerate(leaves)}
need=sum(ids[l] for l in required if not raw[l][0])
V=F(B+2,B)
opts=[(sum(ids[l] for l in leaves if l in t),V*prod(F(q+1,q) for q in t),p,t) for p,(ch,t) in free.items()]
w=0
while 5**(w+1)<=B+1:w+=1
S=F(2,B-1)*(2*(w+1)+F(5,4))
fac=prod(F(q+1,q) for q in fixed)*(1+F(4,5**33))/(1-S)
def v(n,p):
 k=0
 while n%p==0:n//=p;k+=1
 return k
def maxcap(absent=(),forced=(),cost=lambda t:0,budget=0):
 A=set(absent);FQs=set(forced);must=need
 fm={q:sum(ids[l] for l in raw[q][1] if l in ids) for q in FQs}
 for m in fm.values():must|=m
 best_by_mc={}
 for m,value,p,t in opts:
  if t&A:continue
  if any((m&fm[q]) and q not in t for q in FQs):continue
  c=cost(t)
  if (m,c) not in best_by_mc or best_by_mc[m,c]<value:best_by_mc[m,c]=value
 by={i:[] for i in ids.values()}
 for (m,c),value in best_by_mc.items():
  for i in by:
   if m&i:by[i].append((m,c,value))
 @lru_cache(None)
 def dp(mask,k):
  if k<0:return F(0)
  if not mask:return F(1)
  x=mask&-mask
  val=dp(mask^x,k) if not x&must else F(0)
  for m,c,value in by[x]:
   if m&mask==m:val=max(val,value*dp(mask^m,k-c))
  return val
 return fac*dp((1<<len(leaves))-1,budget-cost(fixed))
def up(x):return -((-x.numerator*10**9)//x.denominator)
def cert(name,c):
 assert c<2,(name,c)
 print(name,'upper rounded upward 1e-9:',up(c))
print('B,raw,free,leaf candidates:',B,len(raw),len(free),len(leaves))
cert('1279 absent',maxcap(absent=(1279,)))
if B==1000000:
 cert('186733 present (contains 1279)',maxcap(forced=(186733,)))
 cert('at most 10 leaves below B',maxcap(cost=lambda t:sum(not raw[p][0] for p in t),budget=10))
 cert('at most 5 charged leaves below B',maxcap(cost=lambda t:sum(not raw[p][0] and (p+1)%5==0 for p in t),budget=5))
 cert('at most 28 rows below B',maxcap(cost=len,budget=28))
elif B==10000000:
 pairs=[(823,1249),(823,1459),(823,1993),(823,1999),(823,2539),(823,2557),(823,2917),(823,4999),(823,5077),(823,5113),(823,5119),(823,8191),(1249,1459),(1249,1993),(1249,1999),(1249,2539),(1249,2557),(1459,1999),(1459,2557)]
 for p,q in pairs:cert('both absent '+str((p,q)),maxcap(absent=(p,q)))
 extra=[q for p,q in pairs if p==823]
 forced=fixed|required|raw[1279][1]|set().union(*(raw[q][1] for q in extra))
 print('if 823 absent: forced leaves',sorted(p for p in forced if not raw[p][0]))
 print('if 823 absent: forced charge, charged leaf count',sum(v(p+1,5) for p in forced),sum(not raw[p][0] and (p+1)%5==0 for p in forced))
else:raise ValueError('use 1000000 or 10000000')
print('PASS')
