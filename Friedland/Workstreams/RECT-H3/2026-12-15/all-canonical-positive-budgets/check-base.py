#!/usr/bin/env python3
"""Exact bounded arithmetic input and two normalized cell templates for POSITIVE_T123.
This does not claim full-rank tensor computation or unbounded proof by sample.
"""
from collections import Counter
counts=Counter()
minv=10**9
for L in range(12,20):
 for a in range(7,(L+2)//2+1):
  b=L+2-a
  for c in range(b+1,(a-1)*(b-1)):
   R=(a*b*c+L+c-1)//(L+c)
   E=a*b-R
   d=E-3*(L-2)
   n=3*c-R
   if not(1<=d<=5 and n>0 and E<4*(L-3)):
    continue
   u,eta=divmod(n,2)
   m=u+eta
   v=c-m
   sig=R*(L+c)-a*b*c
   assert 0<=sig<L+c and sig==(6-d)*c-n*L
   assert L>=14 and v>=8 and R>=L+1
   assert 3*v+2*eta+u==R
   if d==1: assert v>=3*m+2
   if d==3: assert v>=5*m+4
   if d==5: assert v>=19 and v>=5*m+14
   if m==1 and eta and d<=4: assert sig-2>=2
   if m==1 and d==1: assert sig-2*eta>=2
   counts[d]+=1
   minv=min(minv,v)
assert sum(counts.values())==40
triangle=[(4,1),(4,2),(1,1),(2,2),(3,3),(2,1),(3,1),(3,2)]
split=[(4,1),(4,2),(3,1),(3,2),(1,3),(1,4),(2,4),(1,1),(1,2),(2,2)]
assert len(set(triangle))==8 and len(set(split))==10
print('d counts:', dict(sorted(counts.items())), 'min v:', minv)
print('Distinct normalized coordinate cells: triangle 8/8; split bridge 10/10.')
