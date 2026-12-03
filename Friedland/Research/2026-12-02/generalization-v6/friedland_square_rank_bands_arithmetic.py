#!/usr/bin/env python3
"""Exact integer verification of all claimed critical-rank staircase intervals.
The general results are proved algebraically; this script is a regression audit.
"""
from math import ceil

def ceil_div(x,y):return (x+y-1)//y

def r0(a,b,c):return ceil_div(a*b*c,a+b+c-2)

checks=0
for n in range(3,1001):
 a=b=n+1;B=n*n;s=2*n
 L=ceil_div(B,2*n+1)
 # Three contiguous rank levels.
 for c in range(max(a,B-L+1),B+1):
  assert r0(a,b,c)==B+1,(n,c,'top')
  checks+=1
 for c in range(n*(n-1)+1,B-L+1):
  assert r0(a,b,c)==B,(n,c,'middle')
  checks+=1
 low=n*(n-1)-(n-1)//2
 for c in range(max(a,low),n*(n-1)+1):
  assert r0(a,b,c)==B-1,(n,c,'lower')
  checks+=1
 # Check no gap in union and that each endpoint belongs to ordered range.
 assert low>=a and n*(n-1)+1<=B-L+1
 # Explicit critical upper c and all lower ranges.
for n in range(3,201):
 for t in range(1,41):
  a=n+1;b=1+n*t;cmax=n*(n-1)*t;r=(n*n-1)*t
  assert a<=b<=cmax<=(a-1)*(b-1)
  assert r0(a,b,cmax)==r
  dmax=ceil_div(n*(1+n*t),(n+1)*(1+t)+1)-1
  for d in range(dmax+1):
   c=cmax-d
   assert c>=b and r0(a,b,c)==r,(n,t,d,c,r0(a,b,c),r)
  if cmax-dmax-1>=b:
   assert r0(a,b,cmax-dmax-1)==r-1
print('SQUARE_THREE_RANK_BANDS_ARITHMETIC_CHECKED',checks)
print('TWO_PARAMETER_RECTANGULAR_PLATEAU_CHECKED',198*40)
