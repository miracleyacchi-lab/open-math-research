#!/usr/bin/env python3
from itertools import product
from verify_F043 import cd,minrank,bounds
count=extra=0;examples=[]
for a in range(3,9):
 for b in range(a,11):
  for c in range(b,min(15,(a-1)*(b-1))+1):
   abc=(a,b,c);r=cd(a*b*c,sum(abc)-2)
   rho=[minrank(abc[(i+1)%3]-1,abc[(i+2)%3]-1,r-1) for i in range(3)]
   if None in rho:continue
   for ks in product(*(range(2,t+1) for t in abc)):
    if any(ks[i]>ks[(i+1)%3]*ks[(i+2)%3] for i in range(3)):continue
    old=True
    for i in range(3):
     for j in range(3):
      if i!=j and (ks[j]<rho[i] or (ks[j]==rho[i] and r-abc[i]+ks[i]>abc[j]-rho[i])):old=False
    if not old:continue
    count+=1
    D,L,_=bounds(abc,r,ks)
    if D<L:
     extra+=1
     if len(examples)<5:examples.append((abc,r,tuple(rho),ks,D,L))
print('PASS_F042_BASIC_RANK_CONDITIONS',count,'NEW_INCIDENCE_EXCLUSIONS',extra)
for e in examples:print('EXAMPLE',e)
