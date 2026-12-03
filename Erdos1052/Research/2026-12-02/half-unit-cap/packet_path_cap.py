"""Effective single-leaf packet height bounds; exact fractions and trial division.
Proof of termination uses the rational-ray theorem, not a numerical cutoff.
"""
from fractions import Fraction as F
from math import isqrt,lcm
from functools import lru_cache
import json

def prime(n):
 return n>=2 and (n==2 or (n%2==1 and all(n%d for d in range(3,isqrt(n)+1,2))))

@lru_cache(None)
def sep(W,T):
 assert T>1 and T.denominator%2==0
 stack=[(1,0,F(1))];gap=T-1;nodes=0;maxbound=0;edges=0
 while stack:
  p,w,f=stack.pop();nodes+=1
  assert T!=f
  gap=min(gap,abs(T-f)/2)
  if f>T:continue
  N=int(1+4*f/(T-f));maxbound=max(maxbound,N)
  for t in range(W-w+1):
   h=1
   while (q:=2**h*5**t*p-1)<=N:
    if q>p and q!=5 and prime(q):
     stack.append((q,w+t,f*F(q+1,q)));edges+=1
    h+=1
 return gap,nodes,edges,maxbound

def norm(w):return F(5**w,2**((5**w).bit_length()-1))

def exponent_cap(coeff,delta):
 # if coeff/2^n >=delta then n<=largest admissible exponent
 n=0
 while F(coeff,2**(n+1))>=delta:n+=1
 return n

def solve(W0):
 ds=[];gammas=[];rows=[]
 for w in range(1,W0+1):
  T=norm(w);delta,nodes,edges,N=sep(w,T);ds.append(delta);gammas.append(1-T/2)
  rows.append(dict(kind='normalized',W=w,T=str(T),delta=str(delta),nodes=nodes,edges=edges,maxbound=N))
 # If b>=8, W>=1 and normalization in (1,2).  Error <2/2^b.
 # If W0=0, b<8. b is a power of 2.
 B=max([7]+[exponent_cap(2,d) for d in ds]);bcap=1<<(B.bit_length()-1)
 # For W>=1 a negative packet has U>=1 if 2^-M<gamma, error <2/2^M.
 # Pure q^j with j>=2 impossible by exact chain and base collision, so M=b.
 Mmax=max([bcap]+[exponent_cap(1,g) for g in gammas]+[exponent_cap(2,d) for d in ds])
 Nmax=1
 for M in range(1,Mmax+1):
  x=2**M
  for W in range(W0+1):
   # U = 2^z*5^W, with U > x/(x+1) and U <2; z<=0.
   z=0
   while (U:=F(5**W,2**z))>F(x,x+1):
    if U<2:
     V=U*F(x+1,x)
     d,nodes,edges,N=sep(W,V)
     cap=exponent_cap(3,d);Nmax=max(Nmax,cap)
     rows.append(dict(kind='packet',M=M,W=W,U=str(U),T=str(V),delta=str(d),nodes=nodes,edges=edges,maxbound=N,Mq_cap=cap))
    z+=1
 a_cap=bcap*lcm(*range(1,Nmax+1))
 return dict(W0=W0,bcap=bcap,Mmax=Mmax,Nmax=Nmax,a_cap=str(a_cap),rows=rows)

if __name__=='__main__':
 import sys
 Wmax=int(sys.argv[1]) if len(sys.argv)>1 else 3
 result=[solve(w) for w in range(Wmax+1)]
 print(json.dumps({'status':'PACKET_PATH_CAPS_EXACT','cases':result,'distinct_targets':sep.cache_info().currsize},indent=2,sort_keys=True))
