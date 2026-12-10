#!/usr/bin/env python3
from functools import lru_cache
from math import prod,isqrt
from pathlib import Path
import sys
bits=int(sys.argv[1]) if len(sys.argv)>1 else 75
end=int(sys.argv[2]) if len(sys.argv)>2 else 90
S=2**104;target=2*S-2**(104-bits)
def ceil(a,b):return (a+b-1)//b
@lru_cache(None)
def possible(n):
 if n<3 or n==5 or n%2==0:return False
 for p in (3,5,7,11,13,17,19,23,29,31,37,41):
  if n%p==0:return n==p
 d=n-1;s=0
 while d%2==0:d//=2;s+=1
 for a in (2,3,5,7,11,13,17):
  x=pow(a,d,n)
  if x in (1,n-1):continue
  for _ in range(s-1):
   x=x*x%n
   if x==n-1:break
  else:return False
 return True
@lru_cache(None)
def path_excess(p):
 z=0
 for _ in range(4):
  q=2*p-1
  if not possible(q):return z+ceil(S,p)+ceil(2*S,4*p-2)
  z+=ceil(S,p);p=q
 return z+ceil(2*S,p-1)
@lru_cache(None)
def subprods(R):
 A=[1]
 for r in R:A += [x*r for x in A]
 return A
@lru_cache(None)
def leaf(m):
 z=ceil(16*S,3*2**(m+13))
 for h in range(m+1,m+12,2):
  if all(h%d for d in range(2,isqrt(h)+1)) and possible(2**h-1):z+=ceil(2*S,2**h-2)
 return z
@lru_cache(None)
def cap(R,m,k):
 B=2**m;A=subprods(R);weights=[0]
 for x in A[1:]:
  p=2*x-1
  while p<=B:p=2*p+1
  for _ in range(4):
   if possible(p):break
   p=2*p+1
  weights.append(path_excess(p))
 D=[0]*len(A)
 for mask in range(1,len(A)):
  bit=mask&-mask;best=D[mask^bit];j=mask
  while j:
   if j&bit:best=max(best,weights[j]+D[mask^j])
   j=(j-1)&mask
  D[mask]=best
 return D[-1]+leaf(m)+ceil(2*k*S,B)
def advance(states,lo,m):
 B=2**m;out=[];visited=coarse=0
 def rec(R,l,u,k,low):
  nonlocal visited,coarse
  visited+=1
  if l>=2*S:return
  if u+2*ceil((2*(len(R)+k)+4)*S,B)>=target:
   coarse+=1
   if u+2*cap(R,m,k)>=target:out.append((R,l,u,k))
  for mask,x in enumerate(subprods(R)):
   w=0
   while 2*x-1<=B and (w==0 or k):
    p=2*x-1
    while p<=low:p=2*p+1
    while p<=B:
     if possible(p):rec(tuple(r for i,r in enumerate(R) if not mask>>i&1)+(p,),l+l//p,u+ceil(u,p),k-int(w>0),p)
     p=2*p+1
    w+=1;x*=5
 for R,l,u,k in states:rec(R,l,u,k,lo)
 return out,visited,coarse
states=[]
for line in Path(f'states{bits}.txt').read_text().splitlines():
 l,u,k,*R=map(int,line.split());states.append((tuple(R),l,u,k))
lo=2**62
for m in range(66,end+1,4):
 states,v,c=advance(states,lo,m);print(m,v,c,len(states),flush=True)
 if not states:break
 lo=2**m
print('CLOSED' if not states else 'UNRESOLVED')
if states:print(states[:3])
