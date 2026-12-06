from math import gcd,lcm
from functools import lru_cache
from collections import Counter
import sys

def cd(x,y):return -(-x//y)
def params(a,b,d):
 S=a+b-2;D=S+d;r=a*b-D;L,e=divmod(D,d);u=min(a-3,b-d-1)
 if not (4<=a<=b and 2<=d<=b-2 and 0<e<d and r>=b and L+1<=b):return None
 qmax=min((d-e)//e,(b-L-1)//L) if L*u>=e else 0
 B=tuple(min(u*i+j*min(L,(D-(d+u)*i)//d) for i in range(L+1) if (d+u)*i<D) for j in range(1,d-e+1))
 return S,D,r,L,e,u,qmax,B

def cap(F,W,h,e,V,B,cols=(),rows=(),upper=None):
 # cols entries (j,U(F-j,W)); rows (j,U(F,W-j)).
 lo=max(0,F*h-W*e);hi=F*h if upper is None else min(upper,F*h)
 if not F or not W or not h:return lo
 for j,x in cols: hi=min(hi,x+j*h)
 for j,x in rows: hi=min(hi,x)
 assert hi>=lo,(F,W,h,e,hi,lo)
 v=min(W,V)
 def ok(x):
  if x<=lo0:return True
  p=max([cd(x,F)]+[cd(x-U,j) for j,U in cols]);t=max([cd(W*e-F*h+x,W)]+[e+cd(x-U,j) for j,U in rows])
  return p<=h and t<=e and all(j*(h-p)>=v*max(0,t+B[j-1]-e) for j in range(1,p+1))
 lo0=lo
 while lo<hi:
  x=(lo+hi+1)//2
  if ok(x):lo=x
  else:hi=x-1
 return lo

@lru_cache(maxsize=200000)
def old_prefix(F,W,h,e,V,B,depth=3):
 U={}
 for i in range(max(0,F-depth),F+1):
  for j in range(max(0,W-depth),W+1):
   c=U.get((i-1,j));rr=U.get((i,j-1))
   upper=c+rr-max(0,(i-1)*h-(j-1)*e) if c is not None and rr is not None else None
   U[i,j]=cap(i,j,h,e,V,B,[(1,c)] if c is not None else (),[(1,rr)] if rr is not None else (),upper)
 return U[F,W]

def chord(n,A,C,t):
 # sharp integer convex chord: endpoints A,C at 0,n.
 q,s=divmod(C-A,n)
 return A+t*q+max(0,t-(n-s))

def grid(F,W,h,e,V,B,tile=6,backpasses=1,multi=True):
 # All entries correspond to subsets of the same full layout, so no extra labels.
 U={}
 # one forward pass with full deletion differences and small disjoint packing.
 for i in range(F+1):
  for j in range(W+1):
   if not i or not j or not h:
    U[i,j]=max(0,i*h-j*e);continue
   lim=min(i*h,U[i-1,j]+h,U[i,j-1],U[i-1,j]+U[i,j-1]-max(0,(i-1)*h-(j-1)*e))
   for a in range(1,min(i,tile)+1):
    for b in range(1,min(j,tile)+1):
     if a==i and b==j:continue
     lim=min(lim,U[a,b]+U[i-a,j-b])
   U[i,j]=cap(i,j,h,e,V,B,[(a,U[i-a,j]) for a in range(1,(i if multi else 1)+1)],[(b,U[i,j-b]) for b in range(1,(j if multi else 1)+1)],lim)
 # use discrete convexity along both axes, then propagate forward again.
 for _ in range(backpasses):
  changed=False
  for j in range(W+1):
   for i in range(1,F):
    best=min(chord(i2-i1,U[i1,j],U[i2,j],i-i1) for i1 in range(i) for i2 in range(i+1,F+1))
    if best<U[i,j]:U[i,j]=best;changed=True
  for i in range(F+1):
   for j in range(1,W):
    best=min(chord(j2-j1,U[i,j1],U[i,j2],j-j1) for j1 in range(j) for j2 in range(j+1,W+1))
    if best<U[i,j]:U[i,j]=best;changed=True
  for i in range(1,F+1):
   for j in range(1,W+1):
    lim=min(U[i,j],U[i-1,j]+h,U[i,j-1],U[i-1,j]+U[i,j-1]-max(0,(i-1)*h-(j-1)*e))
    for a in range(1,min(i,tile)+1):
     for b in range(1,min(j,tile)+1):
      if a==i and b==j:continue
      lim=min(lim,U[a,b]+U[i-a,j-b])
    v=cap(i,j,h,e,V,B,[(a,U[i-a,j]) for a in range(1,(i if multi else 1)+1)],[(b,U[i,j-b]) for b in range(1,(j if multi else 1)+1)],lim)
    if v<U[i,j]:U[i,j]=v;changed=True
  if not changed:break
 return U

@lru_cache(maxsize=10000)
def strengthened(F,W,h,e,V,B,tile=6,backpasses=1):
 return grid(F,W,h,e,V,B,tile,backpasses)[F,W]

def main(a_max=12,b_max=30,max_count=24):
 cnt=Counter();examples=[];perfect=[]
 for a in range(4,a_max+1):
  for b in range(a,b_max+1):
   for d in range(2,b-1):
    z=params(a,b,d)
    if z is None:continue
    S,D,r,L,e,u,qmax,B=z
    lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
    for c in range(lo,hi+1):
     k=r-c;F=r-k*L
     if F<=0:continue
     G=lcm(gcd(r,a),gcd(r,b),gcd(r,c));opts=[(Q,d-e-Q*e,k-F*(Q+1),(b-L-1)//L-Q) for Q in range(qmax+1)]
     if F>max_count or not any(W<=max_count for _,h,W,V in opts):continue
     cnt['eligible']+=1
     old=min(old_prefix(F,W,h,e,V,B[:h]) for _,h,W,V in opts)
     if old<G:cnt['prior_zero']+=1;continue
     new=old;choice=None
     for Q,h,W,V in opts:
      if W>max_count:continue
      x=strengthened(F,W,h,e,V,B[:h]);
      if x<new:new=x;choice=(Q,h,F,W,V)
      if new<G:break
     cnt['improved']+=new<old
     if new<G:
      cnt['extra']+=1;cnt['direct_extra']+=new==0;cnt['perfect_extra']+=r*S==c*D
      row=(a,b,c,r,d,G,old,new,choice)
      if len(examples)<30:examples.append(row)
      if r*S==c*D and len(perfect)<20:perfect.append(row)
  print('a',a,dict(cnt),flush=True)
 print('FINAL',dict(cnt));print('EXAMPLES',examples);print('PERFECT',perfect)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
