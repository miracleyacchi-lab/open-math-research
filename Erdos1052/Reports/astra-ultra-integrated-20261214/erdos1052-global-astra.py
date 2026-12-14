"""Exact exhaustive prefix proof. Python 3.10+, standard library. No upper bound on n or a is assumed."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from bisect import bisect_right

L,R=2,2
nodes=Counter()
solutions=[]
maxcap=0
@lru_cache(None)
def primes(B):
    z=bytearray(b'\1')*(B+1); z[:2]=b'\0\0'
    for q in range(2,isqrt(B)+1):
        if z[q]: z[q*q::q]=bytes((B-q*q)//q+1)
    return [j for j in range(3,B+1,2) if z[j]]

@lru_cache(None)
def powers(k):
    B=1<<k
    out=[]
    for p in primes(B):
        x=p; e=1
        while x<=B:
            out.append((x,p,e)); x*=p; e+=1
    return sorted(out)

@lru_cache(None)
def oddf(x):
    x//=x&-x
    out=[]
    for p in primes(max(4,1<<isqrt(x).bit_length())):
        if p*p>x: break
        while x%p==0:
            out.append(p);x//=p
    if x!=1: out.append(x)
    return tuple(out)

def go(xs=(),F=Q(1),D=0,ord=frozenset(),rep=None,vals=None,leaf=0):
    global maxcap
    if F>=2: return
    if rep is None:rep={}
    if vals is None:vals=Counter()
    nodes[len(xs)]+=1
    if D>=2 and F*(2**(D-1)+1)==2**D:
        solutions.append((D-1,xs))
    a=max(1,D,(F//(2-F)).bit_length())
    if 3 in ord and vals[3] and a%2:a+=1
    if 5 in ord and vals[5] and a%4==2:a+=2 if 3 in ord and vals[3] else 1
    T=Q(2**(a+1),2**a+1)
    cap=1+int((2*L+R-len(rep))*T/(T-F))
    maxcap=max(maxcap,cap)
    if xs and cap<=xs[-1]:return
    pool=powers(cap.bit_length())
    start=bisect_right(pool,(xs[-1],xs[-1]+1)) if xs else 0
    for j in range(start,len(pool)):
        x,p,e=pool[j]
        if x>cap:break
        if p in ord or p in rep or (e>1 and len(rep)==R):continue
        ds=oddf(x+1)
        nl=leaf+int(e==1 and ord.isdisjoint(ds))
        if nl>L:continue
        o=ord|{p} if e==1 else ord
        h=rep if e==1 else {**rep,p:e}
        v=vals.copy();v.update(ds)
        if len(h)+len(v.keys()-o-h.keys())>R:continue
        if any(v[q]>1 for q in o) or any(v[q]>h[q] for q in h):continue
        go(xs+(x,),F*Q(x+1,x),D+((x+1)&-(x+1)).bit_length()-1,o,h,v,nl)

go()
print('nodes',dict(sorted(nodes.items())),'total',sum(nodes.values()),'maxcap',maxcap)
print('solutions',sorted(solutions))
assert sorted(solutions)==[(1,(3,)),(1,(5,9)),(2,(3,5)),(6,(3,5,7,13))]
assert sum(nodes.values())==297 and maxcap==189741

# Second theorem: there need not be any upper bound on R.
from math import prod
C=Q(152,125)
M=8192
# prod(1+1/p^2) over odd primes <=M, then all integer tail by telescoping.
assert prod(Q(p*p+1,p*p) for p in primes(M))*Q(M+1,M)<C
B=769
ps=primes(B)
unbounded=Counter()
visits=0

def unrestricted(i=0,o=frozenset(),used=frozenset(),leaves=0,F=Q(1),D=0,U=C):
    global visits
    visits+=1
    p=ps[i] if i<len(ps) else B+1
    # All undiscovered repeated powers (R >= 3) contribute <= U in total.
    T=Q(2**(D+3),2**(D+2)+1)
    if F>=2 or F*U*Q(p+1,p-1)**2<T:return
    if i==len(ps):
        unbounded[tuple(sorted(q for q in o if q<=19))]+=1
        return
    unrestricted(i+1,o,used,leaves,F,D,U)
    cc=tuple(q for q in oddf(p+1) if q in o)
    if not used.isdisjoint(cc) or len(set(cc))<len(cc):return
    new=leaves+int(not cc)
    if new<=2:
        unrestricted(i+1,o|{p},used|set(cc),new,F*Q(p+1,p),
                     D+((p+1)&-(p+1)).bit_length()-1,U*Q(p*p,p*p+1))
unrestricted()
print('unrestricted',visits,dict(unbounded))
assert set(unbounded)=={(3,5,7,13),(3,5,7,19)}
# Fifth known example for comparison.
xs=(3,5**4,7,11,13,19,37,79,109,157,313)
o=set(xs)-{5**4}
print('fifth leaves',sorted(p for p in o if o.isdisjoint(oddf(p+1))))
assert (2**18+1)*prod(x+1 for x in xs)==2**19*prod(xs)

