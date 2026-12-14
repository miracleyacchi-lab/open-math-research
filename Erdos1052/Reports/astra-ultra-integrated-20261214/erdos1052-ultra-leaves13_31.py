"""Exact prefix certificates for the two-ordinary-leaf branch. Python >=3.9; no external libraries."""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, prod

B = 65536
bad={11,17,19,23,29,31,37,41,43}
def primes(n):
    keep = bytearray([1])*(n+1)
    for k in range(2,isqrt(n)+1):
        if keep[k]:
            keep[k*k::k] = bytes(1+(n-k*k)//k)
    return [k for k in range(3,n+1,2) if keep[k]]

ps = primes(B)

# Local divisibility evidence used by the hand proof.
qs={3,5,7,13,53,73,113,137,197,211,401,421,773,1229,1409,1861,
    2633,181,8191,16381,585889,1515541,61,79,631}|bad
for q in qs:
    if any(q%d==0 for d in range(2,isqrt(q)+1)): raise ArithmeticError(q)
for p,d,n in [(11,2,61),(61,3,7),(61,2,1861),(1861,1,7),(1861,2,1229*1409),
              (1229,2,773),(1409,2,2633),(43,1,11),(43,2,25),(37,3,43),
              (37,2,5*137),(31,3,7),(31,2,37),(211,2,113*197),(211,3,53*73),
              (73,3,7),(73,2,5),(421,1,211),(421,2,17*401),(401,2,53),
              (29,2,421),(41,2,29),(17,2,29),(23,2,53),(19,3,7),
              (19,2,181),(181,1,7),(181,2,16381),(16381,3,37),
              (16381,2,585889),(585889,1,41),(585889,2,37),
              (1515541,1,7),(1515541,2,113)]:
    if (p**d+1)%n: raise ArithmeticError((p,d,n))
for p in [773,2633,137,113,197,17,53,23]:
    if (p+1)%3 or (p*p+1)%5: raise ArithmeticError(p)

def v2(x):
    return (x & -x).bit_length()-1

def prove(second=False):
    cores={3,5,7,13}
    full={3,7}
    forbid=set(bad)
    normal=set(ps)
    if second:
        cores.update({79,631})
        full.update({5,79})
        forbid=bad|{1515541}
    def rejected(p,d):
        n=p**d+1
        return (any(n%q==0 for q in full) or any(n%(q*q)==0 for q in cores)
                or any(n%q==0 for q in forbid))
    if second:
        while True:
            prior=len(forbid)
            normal=set(cores)
            for p in ps:
                if p in cores or p in forbid:continue
                if p>631 and not rejected(p,1) and any((p+1)%q==0 for q in normal):
                    normal.add(p)
                elif p in W and rejected(p,2) and rejected(p,3):
                    forbid.add(p)
            if prior==len(forbid):break
        print('forbidden',len(forbid),len(normal))

    @lru_cache(None)
    def upper(used):
        z=Q(B+1,B)
        for q in ps:
            if q in cores or q in forbid:continue
            for d in [2,3]:
                if second and rejected(q,d):continue
                t=q**d
                if all((t+1)%r for r in used):
                    z=Q(1+(10**14*z*(t+1)//t),10**14)
                    break
            else:
                if q not in W:z=Q(1+(10**14*z*(q**4+1)//q**4),10**14)
        return Q(1+(z*10**8//1),10**8)
    nodes=0
    def visit(o,used,F,D):
        nonlocal nodes
        nodes+=1
        if F>=2 or (not second and o[4:6]==[79,631]):return
        a0=2*((D+3)//2) # smallest even integer >= D+2
        T=Q(2**(a0+1),2**a0+1)
        U=upper(frozenset(used & {3,5,7,13}))
        if F*U*Q(B+1,B-1)**2>=T:
            raise ArithmeticError(('uncertified tail',o))
        for p in ps[bisect_right(ps,o[-1]):]:
            if p not in normal or p%3!=1 or p in forbid or any((p+1)%q==0 for q in forbid):continue
            if F*U*Q(p+1,p-1)**2<T:break
            cc={q for q in o if (p+1)%q==0}
            if not cc or not cc.isdisjoint(used) or any((p+1)%(q*q)==0 for q in cc):continue
            visit(o+[p],used|cc,F*Q(p+1,p),D+v2(p+1))
    o=sorted(cores)
    visit(o,full,prod(Q(p+1,p) for p in o),sum(v2(p+1) for p in o))
    return nodes

W=(qs-{3,5,7,13,79,631,8191})|{523,1741,59,67}
if len(W)!=31:raise ArithmeticError(len(W))
print('W:',sorted(W))
counts=(prove(),prove(True))
if counts!=(48,10):raise ArithmeticError(counts)

print('13 branch: prefix, post-closure nodes:',counts)

