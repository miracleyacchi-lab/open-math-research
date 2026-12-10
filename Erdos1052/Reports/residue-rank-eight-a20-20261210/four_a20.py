#!/usr/bin/env python3
"""Independent exact replay: |P|<=4, a=20, using the prior forced core.
No unknown component size bound: every all-large completion is upper-bounded."""
from math import isqrt
from functools import cache
import json
C=10**9;a=20
Tn=2**21;Td=2**20+1
N=isqrt(max(C+1,2**a+1))+1
sieve=bytearray(b'\1')*(N+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(N)+1):
 if sieve[p]:sieve[p*p::p]=b'\0'*((N-p*p)//p+1)
PS=[p for p in range(2,N+1) if sieve[p]]
def factor(n):
 assert n<=max(C+1,2**a+1)
 out={}
 for p in PS:
  if p*p>n:break
  while n%p==0:n//=p;out[p]=out.get(p,0)+1
 if n>1:out[n]=1
 return out
def combine(x,y):
 z=x.copy()
 for p,e in y.items():z[p]=z.get(p,0)+e
 return z
def capacity(F,S):
 return all(S.get(p,0)<=e+(p==2) for p,e in F.items())
def ge(u,v):return u*Td>=v*Tn
F0={2:a,3:1,5:1,7:1,13:1,11:2};S0={};u0=v0=1
for p,e in F0.items():
 c=p**e;S0=combine(S0,factor(c+1))
 if p!=2:u0*=c+1;v0*=c
assert capacity(F0,S0)
Z=[]
for p in PS:
 if p in F0:continue
 e=2;c=p*p
 while c<=C:
  D=factor(c+1)
  if capacity(F0,combine(S0,D)):Z.append((c,p,e,D))
  e+=1;c*=p
Z.sort();large=C+1
@cache
def loose(i,b):
 u=v=1;used=set()
 for c,p,e,D in Z[i:]:
  if not b:break
  if p in used:continue
  used.add(p);u*=c+1;v*=c;b-=1
 return u*(large+1)**b,v*large**b
# Lower bound for a required component: least integral exponent at the
# cutoff, then skip only exponents certified impossible by fixed capacities.
def required_min(p,e,lower,F,S):
 e=max(e,2)
 while p**e<lower:e+=1
 tests=[q**(v+(q==2)-S.get(q,0)+1) for q,v in F.items()]
 for _ in range(16):
  if all((pow(p,e,m)+1)%m for m in tests):return p**e
  e+=1
 return p**e # safe lower bound even if the next exponent is not feasible
# Stats and exact all-size traversal.
nodes=unresolved=solutions=pruned=overshoot=terminals=0
def walk(i,F,S,u,v):
 global nodes,unresolved,solutions,pruned,overshoot,terminals
 nodes+=1
 b=a+1-S.get(2,0)
 if b<0 or not capacity(F,S):pruned+=1;return
 if ge(u,v):
  if u*Td==v*Tn and set(S)<=set(F) and all(S.get(p,0)==e+(p==2) for p,e in F.items()):solutions+=1
  overshoot+=1;return
 need={p:e for p,e in S.items() if p not in F}
 if len(need)>b:pruned+=1;return
 L,R=loose(i,b)
 if not ge(u*L,v*R):pruned+=1;return
 def upper(all_large):
  A,B=u,v;count=b-len(need);lower=large if all_large or i==len(Z) else Z[i][0]
  for p,e in need.items():
   c=required_min(p,e,lower,F,S);A*=c+1;B*=c
  if not all_large:
   seen=set(need)|set(F)
   for c,p,e,D in Z[i:]:
    if not count:break
    if p in seen or not capacity(F,combine(S,D)):continue
    seen.add(p);A*=c+1;B*=c;count-=1
  return ge(A*(large+1)**count,B*large**count)
 if not upper(False):pruned+=1;return
 terminals+=1
 if upper(True):unresolved+=1
 for j in range(i,len(Z)):
  L,R=loose(j,b)
  if not ge(u*L,v*R):break
  c,p,e,D=Z[j]
  if p in F or e<S.get(p,0):continue
  SS=combine(S,D);FF={**F,p:e}
  if not capacity(FF,SS):continue
  walk(j+1,FF,SS,u*(c+1),v*c)
walk(0,F0,S0,u0,v0)
result={'C':C,'a':a,'candidates':len(Z),'nodes':nodes,'pruned':pruned,'overshoot':overshoot,'all_large_tests':terminals,'unresolved':unresolved,'solutions':solutions}
print(json.dumps(result,sort_keys=True));assert not unresolved and not solutions
