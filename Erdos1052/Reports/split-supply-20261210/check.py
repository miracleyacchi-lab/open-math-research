#!/usr/bin/env python3
"""Exact prime-power forest gap; actual labels factored by trial division.
Upper caps use only necessary tests for prime powers, so false positives safe.
Standard library only."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt, prod
from collections import defaultdict
import hashlib,json
L=F(2)-F(1,2**35)
N=2**18
flags=bytearray(b'\1')*(N+1);flags[:2]=b'\0\0'
for p in range(2,isqrt(N)+1):
 if flags[p]:flags[p*p:N+1:p]=b'\0'*((N-p*p)//p+1)
PR=tuple(i for i in range(2,N+1) if flags[i])
@cache
def factor(x):
 assert 1<=x<=2**36+1
 out=[]
 for p in PR:
  if p*p>x:break
  if x%p==0:
   y=1
   while x%p==0:x//=p;y*=p
   out.append((p,y))
 if x>1:out.append((x,x))
 return tuple(out)
@cache
def base(x):
 if x<3 or x%2==0:return 0
 f=factor(x);return f[0][0] if len(f)==1 else 0

def exact_power(x,k):
 lo=1;hi=1<<((x.bit_length()+k-1)//k)
 while lo<=hi:
  m=(lo+hi)//2;v=m**k
  if v==x:return True
  if v<x:lo=m+1
  else:hi=m-1
 return False

def maybe_prime(x):
 if x<2:return False
 for p in PR[:32]:
  if x%p==0:return x==p
 d=x-1;s=0
 while d%2==0:d//=2;s+=1
 for a in (2,3,5,7,11,13,17):
  if a>=x:continue
  z=pow(a,d,x)
  if z in (1,x-1):continue
  for _ in range(s-1):
   z=z*z%x
   if z==x-1:break
  else:return False
 return True
@cache
def possible_power(x):
 if x<3 or x%2==0:return False
 for p in PR[:32]:
  if x%p==0:
   while x%p==0:x//=p
   return x==1
 if maybe_prime(x):return True
 # If a prime power has exponent >=2, it is a perfect kth power for
 # some prime k <= bit_length. Accepting any perfect power is safe.
 return any(exact_power(x,k) for k in PR if k<=x.bit_length())
@cache
def subsets(R):return tuple(J for i in range(len(R)+1) for J in combinations(R,i))
@cache
def high_leaf_tail(m):
 # h odd prime; h=m+1,...,m+11 tested conservatively; all h>=m+13 allowed.
 return sum((F(2,2**h-2) for h in range(m+1,m+13,2) if flags[h] and maybe_prime(2**h-1)),F(0))+F(16,3*2**(m+13))
@cache
def cap(R,m):
 B=2**m;br={r:2*r*(B+1)-1 for r in R}
 for J in subsets(R):
  if not J:continue
  A=prod(J);h=max(1,(B//A).bit_length());x=(A<<h)-1
  while x<=B:h+=1;x=(A<<h)-1
  while x<max(br[r] for r in J):
   if possible_power(x):
    for r in J:br[r]=min(br[r],x)
    break
   h+=1;x=(A<<h)-1
 return prod(F(b+1,b-1) for b in br.values())/(1-high_leaf_tail(m))
def survive(R,v,m):
 return v<2 and v>=L*(1-F(2*len(R)+4,2**m)) and v*cap(R,m)>=L

def initial(m):
 B=2**m;T={};P={}
 for p in PR:
  if p==2:continue
  if p>B:break
  x=p
  while x<=B:P[x]=p;x*=p
 leaves=sorted(x for x in P if (x+1)&x==0);idx={x:i for i,x in enumerate(leaves)}
 for x,p in sorted(P.items()):
  c=[y for q,y in factor(x+1) if q!=2];used={p};nodes={x};mask=0;v=F(x+1,x)
  if not c:mask=1<<idx[x]
  for q in c:
   if q not in T or T[q][0]&used:break
   u,n,m0,f=T[q];used|=u;nodes|=n;mask|=m0;v*=f
  else:T[x]=(used,nodes,mask,v)
 by=defaultdict(list)
 for x,(u,n,m0,v) in T.items():by[(m0&-m0).bit_length()-1].append((x,u,n,m0,v))
 out=[];count=0
 def rec(i,mask,used,nodes,v,R):
  nonlocal count
  if i==len(leaves):
   count+=1;R=tuple(sorted(R))
   if survive(R,v,m):out.append((R,frozenset(used),frozenset(nodes),v))
   return
  if mask>>i&1:rec(i+1,mask,used,nodes,v,R);return
  rec(i+1,mask,used,nodes,v,R)
  for x,u,n,m0,f in by[i]:
   if m0&mask or u&used:continue
   w=v*f
   if w>=2:continue
   rec(i+1,mask|m0,used|u,nodes|n,w,R+[x])
 rec(0,0,set(),set(),F(1),[])
 return out,count,len(T),leaves

def extend(states,m):
 B=2**m;old=2**(m-4);out=[];count=0
 def rec(R,used,nodes,v,lo):
  nonlocal count
  count+=1
  if v>=2:return
  if survive(R,v,m):out.append((R,used,nodes,v))
  for J in subsets(R):
   A=prod(J);h=max(1,(lo//A).bit_length());x=(A<<h)-1
   while x<=lo:h+=1;x=(A<<h)-1
   while x<=B:
    b=base(x)
    if b and b not in used:
     rr=tuple(sorted((set(R)-set(J))|{x}));rec(rr,used|{b},nodes|{x},v*F(x+1,x),x)
    h+=1;x=(A<<h)-1
 for R,u,n,v in states:rec(R,u,n,v,old)
 return out,count

def digest(states):return hashlib.sha256(json.dumps(sorted(sorted(n) for R,u,n,v in states),separators=(',',':')).encode()).hexdigest()
s,c,n,leaves=initial(16)
print('initial',n,leaves,'visited',c,'survivors',len(s),digest(s))
for m in (20,24,28,32,36):
 s,c=extend(s,m);print('stage',m,'visited',c,'survivors',len(s),digest(s))
assert not s
# Finite closure for every a<=36, no split, complete ordinary component support.
def closure(a,ignore5=False):
 f=factor(2**a+1);c=0;Q=[]
 for p,x in f:
  if ignore5 and p==5:
   while x>1:x//=5;c+=1
  else:Q.append((p,x))
 seen={};H=0
 while Q:
  p,x=Q.pop()
  if p in seen or (ignore5 and (p==5 or x!=p)):return None
  seen[p]=x
  for q,y in factor(x+1):
   if q==2:H+=y.bit_length()-1
   else:Q.append((q,y))
 return H,c,seen
sol=[];binary=[]
for a in range(1,37):
 z=closure(a)
 if z and z[0]==a+1:sol.append((a,2**a*prod(z[2].values())))
 z=closure(a,True)
 if z:binary.append((a,z[1],z[0],sorted(z[2])))
assert sol==[(1,6),(2,60),(6,87360)]
assert binary==[(1,0,2,[3]),(2,1,0,[]),(6,1,4,[7,13]),(10,2,6,[3,7,41])]
print('complete no-split solutions',sol,'pure binary closure',binary)
# Small split mass and odd-a stronger bound.
t=F(1,2**40);Z=t+3*t/(1-t)
assert L/((1-Z)*(1-t*t))<F(2**38,2**37+1)
assert F(1,2**36)>F(1,2**40)
U=F(4,3)*F(16,15)*F(64,63)*F(3072,3071);t=F(1,512)
C=F(4,3)*U/((1-4*t)*(1+t))
assert C<F(64,33) and C*F(75,73)<F(512,257)
# Single-five, sole ordinary supplier and c<=2: path mass is tiny.
qmin=2*5**39-1
assert L*F(qmin+1,qmin-1)*F(5**41+1,5**41)<F(2**38,2**37+1)
assert 2**36+1<qmin
assert F(4,3)*F(qmin+1,qmin)<F(8,5)/F(5**41+1,5**41)
assert F(12,11)*F(14,13)*F(18,17)*F(qmin+1,qmin)<F(32,25)/F(5**41+1,5**41)
print('all arithmetic margins passed')
assert [i for i in range(100) if pow(2,i,125)==124]==[50]
assert pow(2,100,125)==1 and pow(2,10,41)==40 and pow(2,50,101)==100
