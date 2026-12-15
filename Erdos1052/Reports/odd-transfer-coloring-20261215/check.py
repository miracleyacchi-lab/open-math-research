#!/usr/bin/env python3
"""Exact arithmetic: compulsory ownership and small remaining-height searches.
Uses over-enumeration (necessary conditions only), not probable-prime acceptance.
"""
from fractions import Fraction as F
from math import prod, gcd
from itertools import product
from functools import lru_cache
from collections import Counter
import argparse,json,time

COMP={
 3:(3,), 313:(313,157,79), 103:(103,13,7),
 73:(73,37,19), 61:(61,31),127:(127,),199:(199,),499:(499,)
}
FREE=(103,73,61,127,199,499)
FORCED_TWO=(3,)
BASE=(313,)
def v(p,b):
 n=0
 while p%b==0:
  p//=b;n+=1
 return n
def labels(rs):return tuple(p for r in rs for p in COMP[r])
def abundance(ps):return prod(F(p+1,p) for p in ps)
def dyadic(ps):return sum(v(p+1,2) for p in ps)
def charge(ps):return sum(v(p+1,5) for p in ps)
def ownership(X):
 Y=(5**X).bit_length()-1;R=F(5**X,2**Y)
 out=[]
 for bits in product((0,1),repeat=len(FREE)):
  five=tuple(r for r,b in zip(FREE,bits) if b)
  two=tuple(r for r,b in zip(FREE,bits) if not b)
  ps=labels(BASE+five);qs=labels(FORCED_TWO+two)
  if abundance(ps)<2/R and abundance(qs)<R and dyadic(ps)<=Y:
   out.append((five,Y-dyadic(ps)))
 return out

# Unknown roots have h=1 and exact 2-part of the order of 5 is 8.
# Holes are (); marks (-p,) stand for the entire known subtree at p.
# Unknown rows are (h,w,children).  Known mass is charged globally, not in marks.
SMALL=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499)

def v5(n):
 assert n!=0
 return v(n,5)

@lru_cache(maxsize=200000)
def ev(t):
 if not t:return (-1,0,0,1,(),())
 if len(t)==1:return (-t[0],0,0,0,(),(-t[0],))
 h,w,cs=t; es=[ev(c) for c in cs]
 p=2**h*5**w*prod(x[0] for x in es)-1
 H=h+sum(x[1] for x in es); W=w+sum(x[2] for x in es); holes=sum(x[3] for x in es)
 closed=tuple(z for x in es for z in x[4])+(() if holes else (p,))
 marks=tuple(z for x in es for z in x[5])
 return p,H,W,holes,closed,marks

def repl(ts,new,depth=0,root_only=False):
 for i,t in enumerate(ts):
  if i and t==ts[i-1]:continue
  if not t:
   # no marks at root level; root row height one
   if depth==0 and ((len(new)==1 and not strong_root(-new[0])) or (len(new)==3 and new[0]!=1)):continue
   yield tuple(sorted(ts[:i]+(new,)+ts[i+1:]))
  elif len(t)==3:
   for c in repl(t[2],new,depth+1):
    yield tuple(sorted(ts[:i]+((t[0],t[1],c),)+ts[i+1:]))

def strong_root(p):
 if p<=1 or p%8!=1:return False
 u=(p-1)//(2**v(p-1,2))
 return pow(5,4*u,p)==p-1

def solve(X,five,progress=False):
 Y=(5**X).bit_length()-1; known=labels(BASE+five); unknown_h=Y-dyadic(known); known_w=charge(known)
 Fmax=F(2**(Y+1),5**X);known_f=abundance(known); extra=Fmax/known_f
 assert extra>1 and unknown_h>=0
 forbidden=set(labels(tuple(COMP))) # includes known and all forced binary primes
 stats=Counter();seen=set();solutions=set()
 def good(p):
  return p>1 and p%3==1 and p not in forbidden and all(p==q or p%q for q in SMALL) and F(p+1,p)<extra
 @lru_cache(maxsize=200000)
 def good_cached(p):return good(p)
 stack=[((),)*r for r in range(1,unknown_h+sum(strong_root(p) for p in five)+1)]
 while stack:
  ts=stack.pop()
  if ts in seen:continue
  seen.add(ts);stats['states']+=1
  if progress and stats['states']%100000==0:print('progress',X,five,stats['states'],len(stack),flush=True)
  es=tuple(ev(t) for t in ts)
  H=sum(x[1] for x in es);W=sum(x[2] for x in es);holes=sum(x[3] for x in es)
  roots_holes=sum(not t for t in ts)
  closed=tuple(p for x in es for p in x[4]);marks=tuple(p for x in es for p in x[5]);remaining=tuple(p for p in five if p not in marks)
  if H+max(holes-len(remaining),roots_holes-sum(strong_root(p) for p in remaining),0)>unknown_h:continue
  if len(set(closed))!=len(closed) or not all(good_cached(p) for p in closed):continue
  if abundance(closed)>=extra:continue
  if any(x[3]==0 and not strong_root(x[0]) for x in es):continue
  if not holes:
   if H==unknown_h and not remaining:
    e=X+known_w+W
    stats['closed']+=1
    stats['max_closed_e']=max(stats['max_closed_e'],e)
    if e>=41 and e%8==4 and 626*prod(x[0] for x in es)==5**e+1:solutions.add((e,tuple(sorted(closed)),ts))
   continue
  # Note: F is even and hence F-1 is never zero.
  FF=626*prod(x[0] for x in es)
  vmax=v5(FF-1)
  stats['max_v5']=max(stats['max_v5'],vmax)
  nxt=set()
  for p in remaining:nxt.update(repl(ts,(-p,)))
  for h in range(1,unknown_h-H+1):
   for w in range(vmax+1):
    if (h+w)%2!=1:continue
    # remaining slots after replacement, of which len(remaining)
    # can be filled by known marks without additional unknown height.
    for c in range(max(0,unknown_h-H-h-holes+1+len(remaining))+1):
     if H+h+max(0,holes-1+c-len(remaining))>unknown_h:continue
     nxt.update(repl(ts,(h,w,((),)*c)))
  stack.extend(sorted(nxt))
 return dict(X=X,five=five,Y=Y,unknown_h=unknown_h,**stats,identities=len(solutions),solutions=sorted(solutions))

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('Xs',type=int,nargs='+');p.add_argument('--search',action='store_true');p.add_argument('--progress',action='store_true');a=p.parse_args()
 for X in a.Xs:
  own=ownership(X); print(json.dumps(dict(X=X,ownership=own)),flush=True)
  if a.search:
   for five,H in own:
    if H<=8 and X<=12:print(json.dumps(solve(X,five,a.progress)),flush=True)
