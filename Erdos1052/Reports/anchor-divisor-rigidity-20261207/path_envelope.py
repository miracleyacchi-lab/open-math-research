#!/usr/bin/env python3
"""Finite prefix recursion; omitted paths covered by analytic upper envelopes in PROOF.md."""
from fractions import Fraction as F
from math import isqrt
import json
M=128;cut=8192;limit=M*cut
prime=bytearray(b'\1')*(limit+1);prime[:2]=b'\0\0'
for p in range(2,isqrt(limit)+1):
 if prime[p]:prime[p*p:limit+1:p]=b'\0'*((limit-p*p)//p+1)
count=0

def v2(m):return (m&-m).bit_length()-1

def rec(q,A,H,first=False):
 global count;count+=1
 if q>=cut:return A*F(q,q-1)-H+F(2,q-1)
 best=max(A-H,A*(1+F(2,M*q-2))-H+F(M,8*(M*q-2)))
 for m in range(4 if first else 2,M+1,6):
  r=m*q-1
  if not prime[r]:continue
  h=v2(m);best=max(best,rec(r,(A+h)*F(r+1,r),H+h))
 return best
L=[]
for h in range(1,21):
 w=0
 while (p:=2**h*5**w-1)<=2**20:
  if p>=3 and p!=5 and prime[p]:L.append((p,h,w))
  w+=1
rows={};S=F(12311,2**20)
for p,h,w in sorted(L):
 if p==3:continue
 z=min(F(2*(h+1),p-1),rec(p,h*F(p+1,p),h))
 rows[str(p)]=str(z);S+=z
z11=rec(11,(2*F(4,3)+2)*F(12,11),4,True)
assert S<F(33,20) and z11<F(129,100) and S+z11<3
print(json.dumps({'rows':rows,'sum_with_tail':str(S),'path_3_11':str(z11),'total':str(S+z11),'visited_prefixes':count,'status':'PASS'},indent=2))
