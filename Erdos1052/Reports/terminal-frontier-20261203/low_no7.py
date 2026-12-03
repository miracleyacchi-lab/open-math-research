#!/usr/bin/env python3
from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
from collections import Counter
import json,time,sys
B=int(sys.argv[2]) if len(sys.argv)>2 else 8192;X=int(sys.argv[1]);Y=(5**X).bit_length()-1;H=Y-6;A=F(B+2,B+1);ban={3,5,7,79,157,313};lo2=F(1);R=F(313*2**Y,160*5**X);lo5=R*F(5**41,5**41+1)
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
E={p:F(p+1,p-1) for p in leafs}
G=F(0);u=2
while u<=B+1:
 v=1
 while u*v<=B+1:v*=5
 G+=F(5,4*u*v);u*=2
G+=F(5,2*u);C=1/(1-2*G)
# 7 absent would give a uniform cap on S2 (path caps U only).
b=4096; g=F(0);u=2
while u<=b+1:
 v=1
 while u*v<=b+1:v*=5
 g+=F(5,4*u*v);u*=2
g+=F(5,2*u)
cap2=prod(F(p+1,p-1) for p in leafs if p<=b)/(1-2*g)
assert cap2 < F(3*5**X,4*2**Y)*(1-F(1,2**19))
print('forced 7 bound',str(cap2),flush=True)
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
out=[(rem,t,roots,str(f)) for rem,t,roots,f in sorted(rows)]
open(f'rows_no7_{X}.json','w').write(json.dumps(out))
