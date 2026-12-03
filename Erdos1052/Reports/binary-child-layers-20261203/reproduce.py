#!/usr/bin/env python3
"""Independent reverse-prime-power layer enumeration and full-source check.
No imported primary logic. Candidate s uses relaxed child-budget products;
all sources then checked directly, with exact trial-prime tests.
"""
from math import isqrt,prod
from functools import lru_cache
import json,sys,time
K=10**6
cap=(K-1)//2
# Eratosthenes primality, distinct from the primary smallest-factor table.
limit=max(2*K+2,cap+1)
pflag=bytearray(b'\1')*(limit+1);pflag[:2]=b'\0\0'
for p in range(2,isqrt(limit)+1):
 if pflag[p]:pflag[p*p:limit+1:p]=b'\0'*((limit-p*p)//p+1)
primes=[p for p in range(2,limit+1) if pflag[p]]
small=[p for p in primes if p<=isqrt(limit)+1]

def factor(n):
 out=[]
 for p in primes:
  if p*p>n:break
  if n<=limit and pflag[n]:break
  while n%p==0:out.append(p);n//=p
 if n>1:
  # largest n handled is 5^w*K/2 <= K*cap/2.
  assert isqrt(n)<=limit
  out.append(n)
 return out

def isprime(p):
 if p<=limit:return p>1 and bool(pflag[p])
 # Complete trial division if p can be a selected root.
 # For much larger completion labels, use only sound composite witnesses.
 if isqrt(p)<=limit:
  for q in primes:
   if q*q>p:return True
   if p%q==0:return False
  return True
 for q in small:
  if p%q==0:return False
 # Sound necessary Fermat tests; retained labels could be composite.
 return all(pow(q,p-1,p)==1 for q in (2,3,5,7,11,13,17))

def v(n,p):
 assert n>0
 s=0
 while n%p==0:s+=1;n//=p
 return s

@lru_cache(None)
def closure(p):
 if p<7 or p>limit or not pflag[p] or p%6!=1:return None
 f=factor(p+1);L={p};W=f.count(5)
 for q in f:
  if q in (2,5):continue
  t=closure(q)
  if t is None or t[0]&L:return None
  L.update(t[0]);W+=t[1]
 return frozenset(L),W
# Build a list of all squarefree products of compatible root trees. This
# directly enumerates the same J universe without scanning all integers.
Jmap={1:(frozenset(),0)}
for q in primes:
 if q>K:break
 if q%6!=1:continue
 t=closure(q)
 if t is None:continue
 for J,(S,W) in list(Jmap.items()):
  if J*q<=K and not(S&t[0]):
   Jmap[J*q]=(S|t[0],W+t[1])
assert len(Jmap)==4107
# Reverse enumeration: generate root p from child products and w; derive
# possible q^j from factorization of (p-1)/4. No congruence-J progression.
all_layers={};count=[0,0,0,0]
w=0
while 5**w<=cap:
 z=5**w
 for J in sorted(Jmap):
  if J==1:continue
  p=2*z*J-1
  if p%4!=1:continue
  count[0]+=1
  # Cheap exact compositeness tests before factoring a potentially large integer.
  if p<=limit and not pflag[p]:continue
  if pow(2,p-1,p)!=1:continue
  count[1]+=1
  n=(p-1)//4
  for q in sorted(set(factor(n))):
   if q in (2,5) or q>cap:continue
   if w and (q-1)%z:continue
   d=q
   while d<=cap and n%d==0:
    count[2]+=1
    if J>=2*d+1 and pow(2,2*d,p)==p-1 and pow(2,2*(d//q),p)!=p-1 and isprime(p):
     count[3]+=1
     all_layers.setdefault(q,{}).setdefault(d,[]).append((J,w,p))
    d*=q
 w+=2
layers={}
for q,D in all_layers.items():
 d=q;L=[]
 while d in D:
  L.append(sorted(D[d]));d*=q
 if L:layers[q]=L
assert len(layers)==45 and sum(len(row) for L in layers.values() for row in L)==48
print('reverse layer counts',count,'q families',len(layers),file=sys.stderr,flush=True)
# Relax selected witness disjointness. Per-layer cheapest J produces a lower
# bound on total actual child product. This enumerates a superset of all s.
fams=[]
for q,L in sorted(layers.items()):
 opts=[];D=1;M=1
 for row in L:
  D*=q;M*=min(x[0] for x in row)
  if M>K:break
  opts.append((D,M))
 if opts:fams.append(opts)
Ss=set()
def gen(i,s,M):
 Ss.add(s)
 for j in range(i,len(fams)):
  for d,c in fams[j]:
   if M*c<=K:gen(j+1,s*d,M*c)
gen(0,1,1)
print('relaxed s candidates',len(Ss),'max',max(Ss),file=sys.stderr,flush=True)
# Exact source identities without fixed seed roots. Test p|source via
# modular exponent before integer division, with independent order of
# enumeration. For leaf J=1, w>0 automatically. At each nonempty R,
# min w <= max(v5(R+1),v5(R-1)). Only actual roots are necessarily prime.
results=[];search=[0,0,0,0];t0=time.monotonic()
Js=sorted(Jmap)
from bisect import bisect_right
@lru_cache(None)
def full_primality(p):return isprime(p)
def rec(s,R,B,used,roots,last):
 search[0]+=1
 if time.monotonic()-t0>85:raise TimeoutError('incomplete')
 if R==1:
  X=1+sum(w+Jmap[J][1] for J,w,p in roots)
  results.append(dict(s=s,a=2*s,X=X,M=prod(J for J,w,p in roots),roots=sorted(roots)))
  return
 end=max(v(R-1,5),v(R+1,5))
 for J in Js[:bisect_right(Js,B)]:
  C,Cw=Jmap[J]
  if C&used:continue
  for w in range(max(0,last[0]),end+1,2):
   p=2*J*5**w-1
   if p<=1 or p in used or (w,p)<=last or p>R:continue
   search[1]+=1
   if pow(4,s,p)!=p-1:continue
   search[2]+=1
   if R%p or not full_primality(p):continue
   search[3]+=1
   rec(s,R//p,B//J,used|C|{p},roots+((J,w,p),),(w,p))
for s in sorted(Ss):
 rec(s,((1<<(2*s))+1)//5,K,frozenset(),(),(-1,0))
expected=[dict(s=1,a=2,X=1,M=1,roots=[]),
          dict(s=3,a=6,X=1,M=7,roots=[[7,0,13]]),
          dict(s=11,a=22,X=4,M=210343,roots=[[199,0,397],[1057,0,2113]])]
assert json.loads(json.dumps(sorted(results,key=lambda x:x["s"])))==sorted(expected,key=lambda x:x["s"])
# Independent exact global closure for a=2,6,22. For the first two, Y=2,
# base3 exhausts dyadic charge, so e=1. For a22, remaining 7 vertices are
# >=31 and 1 mod6, because 7 and19 in D2, 13 would resupply7.
from fractions import Fraction as F
assert [(x['a'],x['X']) for x in results]==[(2,1),(6,1),(22,4)]
assert 2**2<5<2**3 and 2**9<5**4<2**10
assert set([7,19])<=set().union(*(Jmap[J][0]|{p} for J,w,p in results[-1]['roots']))
assert F(4,3)*prod(F(32+6*i,31+6*i) for i in range(7))<F(512,315)
print(json.dumps(dict(K=K,reverse_counts=count,layer_rows=48,q_families=45,relaxed_s=len(Ss),max_s=max(Ss),complete_sources=results,search_counts=search,all_closed=True),sort_keys=True,indent=2))
