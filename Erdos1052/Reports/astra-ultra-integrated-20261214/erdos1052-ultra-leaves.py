"""Exact prefix certificates for the two-ordinary-leaf branch. Python >=3.9; no external libraries."""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, prod
from collections import Counter

B = 16384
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
def upper(used,block):
    # Bound every repeated prime contribution individually. Extra ordinary
    # bases beyond the mandatory prefix may be double-counted, which is safe.
    def min_exp(q):
        for f in range(4 if q==11 and block==11 else 2,10):
            if all((pow(q,f,r)+1)%r for r in used): return f
        return 10
    core = {3,5,7,19}
    if block==11: core.add(37)
    powers = (q**min_exp(q) for q in ps if q not in core)
    z = Q(B+1,B)*prod(Q(t+1,t) for t in powers)
    return Q(1+(z*10**8//1),10**8)

counts=Counter()
def visit(o,used,F,D,block):
    counts[block]+=1
    if F>=2:return
    a0 = 4*((D+5)//4)   # smallest multiple of four >= D+2
    T = Q(2**(a0+1),2**a0+1)
    U = upper(frozenset(used & {3,5,7,19,37}),block)
    if F*U*Q(B+1,B-1)**2>=T:
        raise ArithmeticError(('uncertified tail',o))
    for p in ps[bisect_right(ps,o[-1]):]:
        if p==block or p%3!=1:continue
        if F*U*Q(p+1,p-1)**2<T:break
        cc={q for q in o if (p+1)%q==0}
        if not cc or not cc.isdisjoint(used) or any((p+1)%(q*q)==0 for q in cc):continue
        visit(o+[p],used|cc,F*Q(p+1,p),D+v2(p+1),block)

for block in (37,11):
    o=[3,5,7,19] if block==37 else [3,5,7,19,37]
    used={q for q in o if any((p+1)%q==0 for p in o)}
    visit(o,used,prod(Q(p+1,p) for p in o),sum(v2(p+1) for p in o),block)
if counts!={37:3,11:28}:raise ArithmeticError(counts)
print('19 branch: excluding 37 ordinary / excluding exact 11^2:',dict(counts))
for p in [11,13,31,37,61,1861,1229,773,523,157,43,131]:
    if p not in ps:raise ArithmeticError(p)
for base,d,forced in [(11,2,61),(61,2,1861),(1861,1,7**2),(1861,2,1229),(1229,2,773),
                      (773,1,3),(773,2,5),(61,1,31),(61,3,7*31*523),(31,3,7**2),
                      (31,2,13*37),(13,1,7),(13,2,5),(523,1,131),(523,2,5),(523,3,7)]:
    if (base**d+1)%forced:raise ArithmeticError((base,d,forced))
print('19 branch: arithmetic checks passed')

