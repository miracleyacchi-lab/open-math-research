#!/usr/bin/env python3
"""Exhaustive finite forest certificate for an infinite domain. Python 3 + SymPy.
No search over n, no bound on number of repeated prime bases or ordinary vertices.
"""
from fractions import Fraction as F
from bisect import bisect_right
from functools import lru_cache
from heapq import heappop, heappush
from sympy import isprime

B=10**12
A=60
S=F(1,B+2)
SCALE=10**18
# Enumerate precisely the downward-complete pure binary trees of root <= B.
# Each entry is (root prime, leaf bitmask, rational abundance).
heap=[]; leaves=[]; nodes=[]; values=[]; groups={}
h=2
while 2**h-1<=B:
    p=2**h-1
    if isprime(p):
        heappush(heap,(p,1<<len(leaves),F(p+1,p)))
        leaves.append(p)
    h+=1
calls=0
while heap:
    p,mask,val=heappop(heap)
    assert not values or p>values[-1]
    # The largest child p is fixed. Enumerate other children in increasing order.
    def extend(start,base,used,v):
        global calls
        x=2*base
        while x<=B+1:
            q=x-1; calls+=1
            if isprime(q): heappush(heap,(q,used,v*F(q+1,q)))
            x*=2
        cap=(B+1)//(2*base)
        for i in range(start,bisect_right(values,cap)):
            q,m,w=nodes[i]
            if not m&used: extend(i+1,base*q,used|m,v*w)
    extend(0,p,mask,val)
    nodes.append((p,mask,val)); values.append(p)
    groups.setdefault(mask,[]).append((val,p))

L=len(leaves)
# Large ordinary vertices are bounded by the small-leaf suffixes and by all
# possible large pure/mixed leaves. The repeated prime powers contribute <=1/(1-S^2).
h=1
while 2**h-1<=B:h+=1
if h%2==0:h+=1
pure=F(2,2**h)*F(4,3)
mixed=F(4,3)*S/(1-S)
U=F(B+2,B)**L/(1-pure-mixed)/(1-S*S)*(1+F(1,2**A))
lo=2/U
assert lo>1
floor=lambda v:v.numerator*SCALE//v.denominator
ceil=lambda v:(v.numerator*SCALE+v.denominator-1)//v.denominator
opts=[[] for _ in leaves]
for m,vs in groups.items():
    i=(m&-m).bit_length()-1
    for v,p in vs:opts[i].append((m,floor(v),ceil(v),p))
@lru_cache(None)
def maxrem(m):
    if m==0:return SCALE
    i=(m&-m).bit_length()-1
    out=maxrem(m^(1<<i))
    for mask,a,b,p in opts[i]:
        if mask&m==mask:out=max(out,(b*maxrem(m^mask)+SCALE-1)//SCALE)
    return out
visited=0; hits=0
loi=floor(lo);hii=2*SCALE
def dfs(m,a,b):
    global visited,hits
    visited+=1
    if a>hii or b*maxrem(m)<loi*SCALE:return
    if m==0:
        hits+=1
        return
    i=(m&-m).bit_length()-1
    dfs(m^(1<<i),a,b)
    for mask,c,d,p in opts[i]:
        if mask&m==mask:dfs(m^mask,a*c//SCALE,(b*d+SCALE-1)//SCALE)
dfs((1<<L)-1,SCALE,SCALE)
print('B',B,'A',A,'S',S,'leaves',leaves)
print('nodes',len(nodes),'groups',len(groups),'parent tests',calls,'visited',visited,'hits',hits)
print('rounded lower target',loi,'scale',SCALE)
assert hits==0
# Finite-a certificate: for even a=40,...,58 factor into integers <=B.
# (Primality of the displayed factors is NOT required for this implication.)
from math import prod
FACTORS={40:[257,4278255361],42:[5,13,29,113,1429,14449],44:[17,353,2931542417],46:[5,277,1013,1657,30269],48:[193,65537,22253377],50:[5,5,5,41,101,8101,268501],52:[17,858001,308761441],54:[5,13,37,109,246241,279073],56:[257,5153,54410972897],58:[5,107367629,536903681]}
for a,fs in FACTORS.items():assert prod(fs)==2**a+1 and max(fs)<=B
assert 2**39+1<=B
# Odd a>=10: 3 is a singleton root, use crude pure leaf path bounds and
# sum all odd Mersenne exponents >=13. This does not rely on previous reports.
odd_cap=F(4,3)*F(4,3)*F(16,15)*F(64,63)/(1-F(1,3072)-mixed)/(1-S*S)*(1+F(1,2**10))
assert odd_cap<2
print('small-a factorization products',len(FACTORS),'odd-a cap',ceil(odd_cap),'scale',SCALE)
print('PASS: all a>=60 excluded; all nonempty repeated-base sparse solutions excluded')
