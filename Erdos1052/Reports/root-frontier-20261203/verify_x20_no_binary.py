#!/usr/bin/env python3
from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
from collections import Counter
import json,time,sys
B=16384;H=40;X=20;Y=46;A=F(B+2,B+1);ban={3,5,79,157,313};lo2=F(1);R=F(313*2**Y,160*5**X);lo5=R*F(5**41,5**41+1)
def factor(n):
 out=[]; d=2
 while d*d<=n:
  while n%d==0:out.append(d);n//=d
  d+=1
 if n>1:out.append(n)
 return out
primes=[p for p in range(7,B+1,6) if p not in ban and all(p%d for d in range(2,isqrt(p)+1))]
cl={};leafs=[];options=[]
for p in primes:
 fac=factor(p+1);children=[q for q in fac if q not in (2,5)]
 if len(children)!=len(set(children)) or any(q not in cl for q in children):continue
 S={p}; L=set();ok=True
 for q in children:
  sq,lq=cl[q]
  if S&sq:ok=False;break
  S|=sq;L|=lq
 if not ok:continue
 if not children:L.add(p);leafs.append(p)
 cl[p]=S,L
 h=sum((q+1 & -(q+1)).bit_length()-1 for q in S)
 t=sum(factor(q+1).count(5) for q in S)
 f=F(2**h*5**t,p)
 assert f==prod(F(q+1,q) for q in S)
 options.append((p,frozenset(L),h,t,f))
full=frozenset(leafs)
# Crude independent D2 relaxation: path caps for each possible leaf, no use of D2 charge.
# As in the previous path theorem, branching at p has next label >=2p(p+2)-1.
E={}
for p in reversed(primes):
 l=min(B,2*p*(p+2)-1);v=F(l+1,l-1)
 # Enumerate parents by reverse factorization; use only ordinary unary parents below l.
 for q in primes:
  if p<q<l and (q+1)%p==0:
   if all(x in (2,5) for x in factor((q+1)//p)):v=max(v,E[q])
 E[p]=F(p+1,p)*v
G=F(0);u=2
while u<=B+1:
 v=1
 while u*v<=B+1:v*=5
 G+=F(5,4*u*v);u*=2
G+=F(5,2*u);C=1/(1-2*G)
by={p:[o for o in options if p in o[1]] for p in leafs}
# Independent packing maximum for arbitrary remaining leaves, with or without using each leaf.
@lru_cache(None)
def maxval(L,h):
 if not L:return F(1)
 p=max(L);v=maxval(L-{p},h)
 for r,S,c,t,f in by[p]:
  if S<=L and c<=h:v=max(v,f/A**c*maxval(L-S,h-c))
 return v
# Enumerate forests directly with decreasing leaf pivot, skip leaves not used.
# D2 leaf cap is evaluated once the exact D5 leaf set is known.
rows=[];low_nodes=0;counts=Counter()
def rec(avail,used,h,t,f,roots):
 global low_nodes
 low_nodes+=1
 if f>R or f*A**(H-h)*maxval(avail,H-h)<lo5:return
 if C*prod(E[p] for p in full-used)<lo2:return
 if not avail:
  if f*A**(H-h)>=lo5:rows.append((H-h,t,tuple(sorted(roots)),f))
  return
 p=max(avail)
 rec(avail-{p},used,h,t,f,roots)
 for r,L,c,w,v in by[p]:
  if L<=avail and h+c<=H:rec(avail-L,used|L,h+c,t+w,f*v,roots+(r,))
rec(full,frozenset(),0,0,F(1),())
print('independent low',len(rows),'nodes',low_nodes,'trees',len(options),'dp',maxval.cache_info(),flush=True)
# Search high vertices with a more permissive source test and separate integer gap evaluation.
small=tuple(p for p in range(2,1000) if all(p%d for d in range(2,isqrt(p)+1)))
def survives(n):
 if any(n%p==0 for p in small if n!=p):return False
 # Fermat rejection (independent of strong MR) is an exact compositeness witness.
 return all(pow(b,n-1,n)==1 for b in (2,3,5,7,11) if b<n)

def budgetcap(n):
 k=0
 while 5**(k+1)<=n:k+=1
 return k
nodes=0;tried=0;kept=0;terminal=0;hits=[];closed=0;t0=time.monotonic();limit=2000000
class Abort(Exception):pass

def visit(rem,t,roots,last):
 global nodes,tried,kept,terminal
 nodes+=1
 if nodes>limit or tried>limit*10 or time.monotonic()-t0>45:raise Abort()
 D=prod(roots);f=F((1<<(H-rem))*5**t,D)
 if f>=R:return
 if not rem:
  terminal+=1;e=X+1+t
  if e>=41 and e%8==4 and all(p%8==1 for p in roots) and 626*D==5**e+1:hits.append((e,roots))
  return
 # p >= last+1, high count <= rem.
 if f*F(last+2,last+1)**rem<lo5:return
 # Tail bound using e>=41 directly if possible; source-size bound otherwise.
 gap=lo5-f
 if gap>0:
  top=R*rem/gap;cap=top.numerator//top.denominator
 else:
  top=R*(rem+1)/(R-f);cap=(top.numerator-1)//top.denominator
 if cap<=last:return
 # Separate enumeration ordering: smooth coefficient first, then every subset product.
 subsets=[(1,())]
 for r in roots:subsets += [(v*r,s+(r,)) for v,s in subsets]
 for w in range(budgetcap((cap+1)//2)+1):
  b=5**w
  for h in range(1,rem+1):
   if (h+w)%2==0:continue
   if h==rem and h!=1:continue
   mul=(1<<h)*b
   if mul>cap+1:continue
   for D0,S in subsets:
    p=mul*D0-1
    if not last<p<=cap:continue
    new=tuple(sorted(set(roots)-set(S)))+(p,)
    if h==rem and any(q%8!=1 for q in new):continue
    tried+=1
    if tried>limit*10 or time.monotonic()-t0>45:raise Abort()
    if survives(p):
     kept+=1;visit(rem-h,t+w,new,p)
for row in sorted(rows):
 try:visit(row[0],row[1],row[2],B)
 except Abort:print('ABORT',closed,nodes,tried,flush=True);break
 closed+=1
print(json.dumps(dict(low_rows=len(rows),low_nodes=low_nodes,tree_count=len(options),closed=closed,nodes=nodes,tried=tried,possible_primes=kept,terminal=terminal,hits=hits,aborted=closed!=len(rows)),sort_keys=True),flush=True)
