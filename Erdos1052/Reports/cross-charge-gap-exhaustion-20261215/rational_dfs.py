from fractions import Fraction as F
from itertools import combinations
from math import prod
from collections import Counter
from time import monotonic

# Probable-prime filter: rejects only with a rigorous compositeness witness.
SMALL=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
def maybeprime(n):
 if n<2:return False
 for p in SMALL:
  if n%p==0:return n==p
 t=n-1;s=0
 while t%2==0:t//=2;s+=1
 for a in [2,3,5,7,11,13,17]:
  x=pow(a,t,n)
  if x in (1,n-1):continue
  for _ in range(s-1):
   x=x*x%n
   if x==n-1:break
  else:return False
 return True

def v(p,q):
 z=0
 while p%q==0:p//=q;z+=1
 return z

def run(X,r,side,limit=1000000):
 Y=(5**X).bit_length()-1; target=F(2**(Y+1),5**X)
 forced={7,13}|({3} if side==5 else set())|({11} if side==5 and r==11 else set())
 start=prod(F(p+1,p) for p in forced)
 if start>=target:return 'base_impossible',{}
 h0=sum(v(p+1,2) for p in forced);w0=sum(v(p+1,5) for p in forced)
 # 7 has true parent 13, and 13 is a source root. 3 is open unless r=11.
 op=((11,) if r==11 else (3,)) if side==5 else ()
 C=Counter();sol=[];starttime=monotonic()
 def rec(last,H,W,openp,P,pending):
  C['nodes']+=1
  if C['nodes']>limit:raise RuntimeError('limit')
  if P>=target or H>Y:return
  if pending and P*F(r+1,r)>=target:return
  left=Y-H
  if left==0:
   C['terminal']+=1
   if pending:return
   e=X+W
   if e<41 or e%4!=2:return
   if any(p%4!=1 or p==r for p in openp):return
   if 2*13*prod(openp)==5**e+1:
    sol.append((e,openp));C['survivor']+=1
   return
  gap=target-P
  z=target*(left+1)/gap;hi=z.numerator//z.denominator
  if pending:hi=min(hi,r)
  if hi<=last:C['sizeprune']+=1;return
  for mask in range(1<<len(openp)):
   kids=tuple(p for i,p in enumerate(openp) if mask>>i&1)
   d=prod(kids);rest=tuple(p for i,p in enumerate(openp) if not mask>>i&1)
   for h in range(1,left+1):
    x=(1<<h)*d
    if x-1>hi:break
    w=0
    while x-1<=hi:
     p=x-1
     good=(p==r and pending and 3 in kids) or (p%3==1 and p!=r and 3 not in kids)
     if p>last and good and p!=5:
      if h<left or p%4==1 and p!=r and all(q%4==1 and q!=r for q in rest):
       C['candidate']+=1
       if maybeprime(p):
        newP=P*F(p+1,p)
        if newP<target:
         rec(p,H+h,W+w,rest+(p,),newP,pending and p!=r)
     x*=5;w+=1
 try:rec(13,h0,w0,op,start,side==5 and r!=11)
 except RuntimeError:return 'limit',dict(C),[]
 return ('survivors' if sol else 'excluded'),dict(C),sol

RSET=(11,23,29,47,59)
def cases(X):
    Y=(5**X).bit_length()-1;T=F(5**X,2**Y)
    out=[]
    if T<F(13,8) and any(T>F(4*(r+1),3*r) for r in RSET):out.append((11,2))
    for r in RSET:
        if 2/T>F(16,13)*F(4*(r+1),3*r):out.append((r,5))
    return out
if __name__=='__main__':
    import sys,json
    cap=int(sys.argv[1]) if len(sys.argv)>1 else 15
    limit=int(sys.argv[2]) if len(sys.argv)>2 else 1000000
    ex=[]
    for X in range(1,cap+1):
        ok=True
        for r,side in cases(X):
            result=run(X,r,side,limit)
            print(json.dumps([X,r,side,result],sort_keys=True,separators=(',',':')),flush=True)
            if result[0] not in ('excluded','base_impossible'):ok=False
        if ok:ex.append(X)
    print('excluded',ex)
