#!/usr/bin/env python3
"""Deterministic rank-one factors for multi-residue Friedland test families.
No randomness. Exact integer coefficients, potentially very large.
All-dimensional full rank is an OPEN question; do not infer it from finite runs.
"""
from fractions import Fraction

def parameters(n,t,s):
 assert all(isinstance(x,int) for x in (n,t,s))
 assert n>=3 and t>=1 and 2<=s<=n-1
 a=n+1;b=n*t+s+1;h=(n-1)*t+s-1;c=n*h;q=n-s;r=a*h+q
 D=a+b+c-2
 assert a<=b<=c<=(a-1)*(b-1)
 assert (a*b*c+D-1)//D==r
 assert r*D-a*b*c==q*(t+n+1)
 return a,b,c,r,h,q

def factors(n,t,s,mod=None):
 a,b,c,r,h,q=parameters(n,t,s)
 vals=[]
 for u in range(r):
  ell=u+1
  y=[pow(ell,j,mod) if mod else ell**j for j in range(b)]
  if u<a*h:
   g,i=divmod(u,a)
   x=[0]*a
   x[i]+=1;x[(i+1)%a]+=ell;x[(i+2)%a]+=ell*ell
   z=[0]*c
   if i<n:z[g*n+i]=1
   else:
    for k in range(n):z[g*n+k]=1
  else:
   v=u-a*h
   x=list(range(1,a+1))
   z=[pow(k+1,v+1,mod) if mod else (k+1)**(v+1) for k in range(c)]
  if mod:
   x=[v%mod for v in x];y=[v%mod for v in y];z=[v%mod for v in z]
  vals.append([x,y,z])
 return vals

if __name__=='__main__':
 from pprint import pprint
 for (n,t,s) in [(3,1,2),(4,1,2),(5,2,4)]:
  a,b,c,r,h,q=parameters(n,t,s)
  print('FORMAT',a,b,c,'RANK',r,'GROUPS',h,'SHARED',q,'TOTAL_FACTORS',len(factors(n,t,s,101)))
