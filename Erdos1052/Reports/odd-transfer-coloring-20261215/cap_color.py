#!/usr/bin/env python3
"""Color-separated finite-prefix path caps; exact rational arithmetic."""
from check import *
from math import isqrt
from itertools import product
B=100000
H2=1+F(1,2**14)  # use only a>=14, no extra earlier prime-index theorem
H5=1+F(1,5**41)
def closures():
 spf=list(range(B+2))
 for i in range(2,isqrt(B+1)+1):
  if spf[i]==i:
   for j in range(i*i,B+2,i):
    if spf[j]==j:spf[j]=i
 g={}
 for p in range(3,B+1,2):
  if spf[p]!=p or p==5:continue
  n=p+1; ch=[]; ok=True
  while n>1:
   q=spf[n]; k=0
   while n%q==0:n//=q;k+=1
   if q in (2,5):continue
   if k!=1 or q not in g:ok=False;break
   ch.append(q)
  if not ok:continue
  t={p}
  for q in ch:
   if t&g[q][1]:ok=False;break
   t|=g[q][1]
  if ok:g[p]=(tuple(ch),frozenset(t))
 return g
G=closures()
assert len(G)==1697
def path_caps(fixed,excluded):
 fixed=(fixed,) if isinstance(fixed,int) else tuple(fixed)
 closed=frozenset().union(*(G[r][1] for r in fixed));denied=closed|set(excluded)
 assert not closed&set(excluded)
 free={p:t for p,t in G.items() if not t[1]&denied}
 parents={p:[] for p in free}
 for p,(ch,_) in free.items():
  for q in ch:parents[q].append(p)
 best={}
 for p in sorted(free,reverse=True):
  best[p]=F(p+1,p)*max([F(1)]+[best[q] for q in parents[p]])
 caps={p:best[p]*F(B+2,B) for p,(ch,_) in free.items() if not ch}
 w=0
 while 5**(w+1)<=B+1:w+=1
 S=F(2,B-1)*(2*(w+1)+F(5,4))
 return abundance(closed)/(1-S),caps
LEAF={r:next(p for p in COMP[r] if not G[p][0]) for r in COMP}
def band(five, allocation=False):
 two=tuple(r for r in FREE if r not in five)
 ps=labels((313,)+five);qs=labels((3,)+two)
 A,Bc=path_caps(3,ps); C,Dc=path_caps(313,qs)
 alo=abundance(qs); clo=abundance(ps)
 if not allocation:
  ahi=A*prod(Bc.values())*H2;chi=C*prod(Dc.values())*H5
  return [(max(alo,2/chi),min(2/clo,ahi))]
 # compulsory leaf paths consume exactly one color; optional leaf paths
 # may be absent, then assigning either color only increases caps.
 for r in two:A*=Bc.pop(LEAF[r])
 for r in five:C*=Dc.pop(LEAF[r])
 assert Bc.keys()==Dc.keys() # any optional leaf, not in required labels
 leaves=sorted(Bc)
 ret=[]
 for bits in product((0,1),repeat=len(leaves)):
  ahi=A*H2*prod(Bc[p] for p,b in zip(leaves,bits) if b==0)
  chi=C*H5*prod(Dc[p] for p,b in zip(leaves,bits) if b==1)
  lo=max(alo,2/chi);hi=min(2/clo,ahi)
  if lo<hi:ret.append((lo,hi))
 return ret

def merge(bands):
 out=[]
 for l,h in sorted(bands):
  if l>=h:continue
  if out and l<=out[-1][1]:out[-1]=(out[-1][0],max(out[-1][1],h))
  else:out.append((l,h))
 return out
def forest_cap(fixed,excluded=()):
 a,c=path_caps(fixed,excluded)
 return a*prod(c.values())

def verified_core():
 # e odd is independently impossible (3 repeated); this computation
 # excludes e=2 mod4 in the odd-a branch.
 assert H2*H5*forest_cap((3,13))<2
 # All nonbase compulsory labels, including the new 397, verified
 # without relying on previous mandatory-prime tables.
 mandatory=sorted(set(labels(tuple(COMP)))-{3,313,157,79})
 for p in mandatory+[397]:
  u=H2*H5*forest_cap((3,313),(p,))
  assert u<2
  print('absent',p,'upper',float(u),flush=True)
 assert G[397][1]==frozenset({397,199})
 print('mandatory primes, including 397, verified',flush=True)

if __name__=='__main__':
 import sys
 verified_core()
 upto=int(sys.argv[1]) if len(sys.argv)>1 else 100
 alloc='--allocation' in sys.argv
 bands={}
 for bits in product((0,1),repeat=6):
  f=tuple(p for p,b in zip(FREE,bits) if b)
  bands[f]=merge(band(f,alloc))
 merged=merge([i for b in bands.values() for i in b])
 print('merged bands',len(merged),[(float(l),float(h)) for l,h in merged],flush=True)
 # Rational bound on density: ln(h/l)<=h/l-1 and ln 2>69/100.
 density=F(100,69)*sum((h-l)/l for l,h in merged)
 assert density<F(3,10)
 print('density <',float(density),flush=True)
 for X in range(7,upto+1):
  Y=(5**X).bit_length()-1;R=F(5**X,2**Y)
  possible=[(f,H) for f,H in ownership(X) if any(l<=R<=h for l,h in bands[f])]
  if possible:print(X,possible,flush=True)
