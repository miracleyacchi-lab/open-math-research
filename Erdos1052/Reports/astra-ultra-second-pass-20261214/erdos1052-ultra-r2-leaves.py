"""Exact prefix certificates for the two-ordinary-leaf branch. Python >=3.9; no external libraries."""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, prod

B = 1048576
def primes(n):
    keep = bytearray([1])*(n+1)
    for k in range(2,isqrt(n)+1):
        if keep[k]:
            keep[k*k::k] = bytes(1+(n-k*k)//k)
    return [k for k in range(3,n+1,2) if keep[k]]

ps = primes(B)
def v2(x):
    return (x & -x).bit_length()-1


@lru_cache(None)
def upper(used):
    def min_exp(q):
        for f in range(3,8):
            if (q,f) in [(11,4),(37,3)]:continue
            if all((pow(q,f,r)+1)%r for r in used): return f
        return 8
    core = {3,5,7,13}
    z=Q(2*B*B,2*B*B-1)
    for q in ps:
        if q in core:continue
        t=q**min_exp(q)
        z=Q(1+(10**14*z*(t+1)//t),10**14)
    return Q(1+(z*10**10//1),10**10)

patterns=([79,631,883],[103,229,823])
def verify(limit,use5,use13):
    m=Q(1,limit)
    if use5:m+=Q(1,17**2)
    if use13:m+=Q(1,(31 if limit==9500 else 47)**2)
    nodes=0
    def visit(o,used,F,D):
        nonlocal nodes
        nodes+=1
        if F>=2 or (limit==2900 and o[4:7] in patterns):return
        a0=2*((D+3)//2)
        if 5 in used:a0=4*((D+5)//4)
        T=Q(2**(a0+1),2**a0+1)
        U=upper(frozenset(used & {3,5,7,13}))/(1-m)
        if F*U*Q(B+1,B-1)**2>=T:
            raise ArithmeticError(('escape',limit,use5,use13,o))
        for p in ps[bisect_right(ps,o[-1]):]:
            if p%3!=1:continue
            if F*U*Q(p+1,p-1)**2<T:break
            cc={q for q in o if (p+1)%q==0}
            if not cc or not cc.isdisjoint(used) or any((p+1)%(q*q)==0 for q in cc):continue
            visit(o+[p],used|cc,F*Q(p+1,p),D+v2(p+1))
    o=[3,5,7,13]
    used={3,7}
    if use5:used.add(5)
    if use13:used.add(13)
    visit(o,used,prod(Q(p+1,p) for p in o),sum(v2(p+1) for p in o))
    return nodes

for k in [9500,2900]:
    a=[verify(k,i,j) for i,j in [(0,0),(1,0),(0,1),(1,1)]]
    if a!={9500:[69,3,8,1],2900:[76,3,7,1]}[k]:raise ArithmeticError(a)
    print('mass',k,a)
good=[q for q in ps if q>=11 and q%5 in (1,4) and q%13 not in (5,8)]
tail=Q(1,5*(B-10))
scale=10**17
counts=[(9500,1,1,2741),(9500,1,0,1381),(9500,0,1,659),(9500,0,0,521),
        (2900,1,1,241),(2900,1,0,211),(2900,0,1,191),(2900,0,0,181)]
for k,w,v,T in counts:
    bound=tail+Q(sum(1+scale//(q*q) for q in good if q>T),scale)
    if bound+Q(w,11**4)+Q(v,37**3)>=Q(1,k):raise ArithmeticError((k,w,v,T))
    print(k,w,v,T,bisect_right(good,T))
if not Q(1,9500)-Q(1,11**4)-Q(1,37**3)>Q(1,58100):raise ArithmeticError('mass')
for q in (17,23):
    if (q+1)%3 or (q*q+1)%5:raise ArithmeticError(q)
print('small list',good[:19]+[31])

