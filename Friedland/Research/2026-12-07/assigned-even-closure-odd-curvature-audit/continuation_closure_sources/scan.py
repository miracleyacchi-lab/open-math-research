#!/usr/bin/env python3
"""Exact finite arithmetic coverage from previously proved geometric sufficient criteria.
No numerical rank tests or conjectural interpolation. Python 3.10+.
"""
from math import gcd,lcm
from collections import Counter
import json,sys,time

def cd(a,b): return -((-a)//b)
def rank(s,m): return cd(s*m*m,m+s-1)
def tail(s):
 d=s-1;return 2*d*d+d-(4 if d%2==0 else 2)

def coin_exact(D,w,k,L):
 # Exactly D_i=2*x_i+3*y_i, with the two aggregate capacities.
 # More than 6 width-three blocks can be useful at small widths; the menu is sufficient, not exhaustive.
 for q3 in range(w%2,min(w//3,12)+1,2):
  q2=(w-3*q3)//2
  lo=[];hi=[]
  for di in D:
   l=max(0,cd(di-2*q2*L,3)); l+=(di-l)%2
   u=min(q3*L,di//3);u-=(u-di)%2
   if l>u:break
   lo.append(l);hi.append(u)
  else:
   n=max(sum(lo),cd(sum(D)-2*q2*k,3));n+=(sum(D)-n)%2
   if n<=min(sum(hi),q3*k):
    left=n-sum(lo);y=lo[:]
    for i in range(len(D)):
     t=min(left,hi[i]-y[i]);y[i]+=t;left-=t
    x=[(di-3*yi)//2 for di,yi in zip(D,y)]
    assert left==0 and sum(x)<=q2*k and sum(y)<=q3*k
    assert all(0<=xi<=q2*L and 0<=yi<=q3*L and 2*xi+3*yi==di for xi,yi,di in zip(x,y,D))
    return q2,q3,x,y
 return None

def coin(D,w,k,L):
 p=coin_exact(D,w,k,L)
 if p is not None:return p
 # Increase demands (decreasing true residual) to absorb unused budget.
 slack=k*w-sum(D)
 if slack<=0:return None
 for i in (0,len(D)-1,min(range(len(D)),key=D.__getitem__)):
  DD=D[:];DD[i]+=slack
  p=coin_exact(DD,w,k,L)
  if p is not None:return p
 DD=D[:];q,r=divmod(slack,len(D));DD=[x+q+(i<r) for i,x in enumerate(DD)]
 return coin_exact(DD,w,k,L)

def independent(s,m,h):
 d=s-1;r=rank(s,m);W=m-h;k=r-s*W;e=d-h;Q=h*h-k;L=min(h,k,(d-2*e)//2)
 if not (1<=k<=h*h and Q>0 and L>=1):return False
 # Balanced ownership, no assertion of necessity.
 z=[k//s+int(i<k%s) for i in range(s)]
 if max(z)>k:return False
 for F in (0,2,3,4,5):
  if W-F<4:continue
  U=Q-e*F
  if U<=0:continue
  # Symmetric head counts, or the nearest unequal split. Baseline eF affects both.
  w0=(W-F)//2;w1=W-F-w0
  if min(w0,w1)<2:continue
  A0=U-2*e*w0;A1=U-2*e*w1
  if min(A0,A1)<0:continue
  parity=A0%2;assert A1%2==parity
  T=[];lo=[];hi=[];MJ=[]
  for zz in z:
   M=0 if zz==0 else min(U,2*h-2) if zz==1 else min(2*U,2*zz*(h-1))
   J=U if zz>=h else min(U,zz*(2*h-zz-1))
   c0=min(A0,J);c0-=(c0-parity)%2
   c1=min(A1,J);c1-=(c1-parity)%2
   # -1 is a signed target, representing oversupply. For both positive residuals use even total <= M.
   t=min(c0+c1,M-M%2)
   l=max(-parity,t-c1);u=min(c0,t+parity)
   l+=(parity-l)%2;u-=(u-parity)%2
   if l>u:break
   T.append(t);lo.append(l);hi.append(u);MJ.append((M,J))
  else:
   t0=max(sum(lo),s*A0-2*k*w0);t0+=(s*A0-t0)%2
   cap=min(sum(hi),sum(T)-(s*A1-2*k*w1))
   if t0>cap:continue
   # Use a centered target if possible; try endpoints and midpoint as well.
   cap-=(cap-t0)%2
   mid=t0+2*((cap-t0)//4)
   for desired in dict.fromkeys((mid,t0,cap)):
    # Start each entry nearest its local center and distribute adjustments.
    R0=[max(l,min(u, ((t//2-parity)//2)*2+parity)) for l,u,t in zip(lo,hi,T)]
    diff=desired-sum(R0)
    for i in range(s):
     delta=min(diff,hi[i]-R0[i]) if diff>=0 else max(diff,lo[i]-R0[i]);R0[i]+=delta;diff-=delta
    assert diff==0
    R1=[t-u for t,u in zip(T,R0)]
    if any(max(0,u)+max(0,v)>M or max(0,u,v)>J for u,v,(M,J) in zip(R0,R1,MJ)):continue
    D0=[(A0-u)//2 for u in R0];D1=[(A1-v)//2 for v in R1]
    if min(D0+D1)<0:continue
    p0=coin(D0,w0,k,L)
    if p0 is None:continue
    p1=coin(D1,w1,k,L)
    if p1 is None:continue
    # Verify the literal inequalities of the generalized GUC theorem, not just planning formulas.
    for j,(p,A,w) in enumerate(((p0,A0,w0),(p1,A1,w1))):
     q2,q3,x,y=p;assert 2*q2+3*q3==w
     assert all(0<=a<=q2*L for a in x) and sum(x)<=q2*k
     assert all(0<=b<=q3*L for b in y) and sum(y)<=q3*k
    for i,(M,J) in enumerate(MJ):
     u=max(0,A0-4*p0[2][i]-6*p0[3][i]);v=max(0,A1-4*p1[2][i]-6*p1[3][i])
     assert u+v<=M and max(u,v)<=J
    return True
 return False

def short(s,m):
 # Prior short-head scalar block sufficient condition (Result 2).
 d=s-1;K=cd(s*d*d,m+d);Q=d*d-K;H=2*K*(d-1);n=2*s;W=m-d;c=min(d,2*K)
 if not 1<=K<=d:return False
 b,t=divmod(W,n)
 if b<2:return False
 l0=max(0,Q-c*b);l1=max(0,Q-c*(b+1))
 return l0<=2*d-3 and (n-t)*l0+t*l1<=H

def solve(s,m):
 d=s-1;r=rank(s,m);K=r-s*(m-d)
 if r%s==0:
  h=m-r//s
  if 0<=h<=d and h*h<=(d-h)*(m-h):return 'pure'
 if short(s,m):return 'short'
 # Prior disjoint component theorem arithmetic is explicitly replayed with no s>=100 restriction;
 # its geometric transfer only needs k<=d, A>=2H and the checked quotas.
 n=s-K;S=K*(m+d)-s*d*d
 if (s+1)//2<=K<s and n%2==0 and 0<=S<n and m==cd(s*d*d,K)-d:
  try:
   from disjoint import plan
   if d*d-K>=2*(d-1) and d//2>=1:
    plan(s,K);return 'shared'
  except AssertionError:pass
 h0=m-r//s
 for h in range(max(2,h0),d+1):
  if independent(s,m,h):return 'independent'
 return 'uncovered'

def main():
 start=time.monotonic();all_counts=Counter();missing=[]
 for s in range(5,100):
  ct=Counter()
  for m in range(2*s,tail(s)):
   if m>=2*s+2 and rank(s,m)==rank(s,m-2)+2*s:continue
   method=solve(s,m);ct[method]+=1
   if method=='uncovered':missing.append((2*s,m,rank(s,m)))
  all_counts.update(ct)
  print(s,dict(ct),flush=True)
 print('TOTAL',dict(all_counts),'seconds',round(time.monotonic()-start,3),flush=True)
 with open('uncovered.json','w') as f:json.dump(missing,f,separators=(',',':'))
if __name__=='__main__':main()
