"""Independent small run. No target-prime reverse lists, no algebraic last step,
no even-row exclusions before the final call, no special treatment of f=1 or 2.
"""
from array import array
from bisect import bisect_left,bisect_right
from fractions import Fraction
from math import isqrt,prod
from functools import lru_cache
from collections import Counter

N=42_000_000
least=array('I',[0])*(N+1)
for p in range(3,isqrt(N)+1,2):
    if not least[p]:
        for k in range(p*p,N+1,2*p):
            if not least[k]:least[k]=p
pp=array('I',[0])*(N+1)
for p in range(3,N+1,2):
    if least[p]:continue
    i=p
    while i<=N:
        pp[i]=p
        i*=p
values=[i for i in range(3,N+1,2) if pp[i]]
def base(v):
    if v<=N:return pp[v]
    assert isqrt(v)<=N
    for p in values:
        if p*p>v:break
        if p!=pp[p] or v%p:continue
        while v%p==0:v//=p
        return p if v==1 else 0
    return v
def v2(v): return (v&-v).bit_length()-1
@lru_cache(100000)
def factors(t):
    t>>=v2(t)
    out=set()
    while t>1:
        p=least[t] or t
        out.add(p)
        t//=p
    return frozenset(out)
def walk(s,low,R,blocks,used,tails,possible):
    calls[s]+=1
    A,V=R.numerator,R.denominator
    h=v2(A)
    if not s:
        if h>=2 and R*(1+Fraction(1,1<<(h-1)))==2:
            n=(1<<(h-1))*prod(blocks)
            assert prod(t+1 for t in blocks)*((1<<(h-1))+1)==2*n
            hits.append(n)
        return
    gap=2*V-A
    E=1<<max(h+s-1,1)
    while E*gap<=A:E*=2
    maximum=1+(4*V*s*E-1)//(E*gap-A)
    assert maximum<=N,(blocks,maximum)
    raw[s]=max(raw[s],maximum)
    for k in range(bisect_left(values,low),bisect_right(values,maximum)):
        x=values[k]
        if (x+1)//2 in tails or pp[x] in used:continue
        possible2=possible|factors(x+1)
        t=x
        R2=R
        used2=used
        blocks2=blocks
        while True:
            p=base(t)
            if not p or p in used2:break
            R2*=Fraction(t+1,t)
            if R2>=2:break
            used2=used2|{p}
            blocks2=blocks2+(t,)
            # Only the reduced numerator of the directly multiplied fraction matters.
            pending={q for q in possible2 if R2.numerator%q==0}
            if len(pending)<s and pending.isdisjoint(used2):
                walk(s-1,x+2,R2,blocks2,used2,tails|{t},possible2)
            t=2*t-1
assert __debug__
hits=[]
for b in range(1,7):
    calls=Counter()
    raw=Counter()
    walk(b,3,Fraction(1),(),set(),set(),set())
    print('b',b,'calls',sum(calls.values()),'max head bound',max(raw.values()),'cumulative',sorted(hits),flush=True)
assert sorted(hits)==[6,60,90,87360,146361946186458562560000]
