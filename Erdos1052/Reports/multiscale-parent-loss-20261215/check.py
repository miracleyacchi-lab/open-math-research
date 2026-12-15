"""Exact prefix carry and independent-star regression; not a finite H2 proof."""
from random import Random
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
import sympy as sp
rng=Random(1052)
C=Counter()
def add(p,q):
    a=dict(p)
    for i,v in q.items():a[i]=a.get(i,0)+v
    return {i:v for i,v in a.items() if v}
def mul(p,q):
    a={}
    for i,v in p.items():
        for j,w in q.items():a[i+j]=a.get(i+j,0)+v*w
    return {i:v for i,v in a.items() if v}
def scale(p,v,k=0):return {i+k:v*a for i,a in p.items()}
def val(p):return sum(a*5**i for i,a in p.items())
def norm(p):return sum(abs(a) for a in p.values())

def inspect(rows,roots):
    parent={v:u for u,(_,_,ch) in enumerate(rows) for v in ch}
    K0=len(rows);order=sorted((i for i in range(K0) if rows[i][1]),key=lambda i:(rows[i][1],rng.random()))
    K=len(order);Y=sum(h for h,w,ch in rows);d=Y-K
    def rec(v,cut):
        if v in cut:return {0:-1}
        h,w,ch=rows[v]
        a={0:1}
        for u in ch:a=mul(a,rec(u,cut))
        return add(scale(a,2**h,w),{0:-1})
    for j in range(K):
        A=set(order[:j]);cut=set(order[j:]);m=rows[order[j]][1];P={0:2}
        for v in roots:P=mul(P,rec(v,cut))
        assert all(v%2==0 for v in P.values()) and norm(P)<=2*3**(d+j)
        U=add(P,{0:-1});C['prefix polynomials']+=1
        # independent ideal enumeration on selected original ancestor poset
        ancestors={}
        for i in A:
            v=i;anc=set()
            while v in parent:
                v=parent[v]
                if v in A:anc.add(v)
            ancestors[i]=anc
        if j<=11:
            ids=[]
            for bits in product((0,1),repeat=j):
                M={v for v,z in zip(order[:j],bits) if z}
                if all(ancestors[v]<=M for v in M):ids.append(M)
            I=len(ids);B=len(set().union(*ancestors.values())) if ancestors else 0
            assert len(P)<=I and I*4**B<=2**j*3**B
            terminal=A-set().union(*ancestors.values()) if ancestors else A
            star={v:[t for t in rows[v][2] if t in terminal] for v in A}
            star={v:ls for v,ls in star.items() if ls}
            assert I<=Q(2**(j-len(star)))*prod(1+Q(1,2**len(ls)) for ls in star.values())
            if star:C['nonempty star constraints']+=1
            C['exact ideal counts']+=1
        else:I=2**j
        if val(U)%5**m==0:
            r=[];last=0;runs=[]
            for i in range(m):
                u=U.get(i,0);assert (last-u)%5==0
                last=(last-u)//5;assert last%2==1
                r.append(last)
                if i==0 or u:runs.append(1)
                else:
                    assert r[i-1]==5*r[i]
                    runs[-1]+=1
            assert 4*sum(map(abs,r))<=norm(U)
            assert sum(5**k-1 for k in runs)<=norm(U)
            s=len(runs)
            assert s<=1+I and 5**m*s**s<=(s+norm(U))**s
            assert m<=2*(d+j+2)*I
            C['protected prefix carry controls']+=1

for _ in range(3500):
    n=rng.randrange(1,13);children=[[] for i in range(n)];roots=[]
    for i in range(n):
        if not i or rng.randrange(3)==0:roots.append(i)
        else:children[rng.randrange(i)].append(i)
    rows=[(rng.randrange(1,4),rng.randrange(5),ch) for ch in children]
    inspect(rows,roots)
# True local source factorizations; repeated primes as separate occurrences, not UPN witnesses.
for e in range(1,23):
    rows=[]
    def addp(p):
        f=sp.factorint(p+1);i=len(rows);rows.append(None)
        ch=[addp(int(q)) for q,k in f.items() if q not in (2,5) for _ in range(k)]
        rows[i]=(int(f.get(2,0)),int(f.get(5,0)),ch)
        return i
    roots=[addp(int(p)) for p,k in sp.factorint((5**e+1)//2).items() for _ in range(k)]
    if sum(w for h,w,ch in rows)<e:inspect(rows,roots)
# Endpoint inequalities at x=512 and monotone rational bounds: x^4/2^x decreases.
x=512
assert 80*x**3<=2**x//4 and 12800*x**4<=2**x
assert (x+1)**4<2*x**4
assert 32*x+1<x*x and x*x-4*x>=2*x
assert 3*(x+1+9+3)<=4*x and 10+2*9+2<=x
assert 4**3>2*3**3
assert 13<=2**4
# L/6-2>=8 ln(5L) at 1024 via ln(5120)<9 (e^9>5120)
assert Q(1024,6)-2>=8*9
assert sum(Q(9**k,prod(range(1,k+1))) for k in range(20))>5120
assert Q(1,6)>Q(8,1024)
assert 3*6144*4==73728
for k in sorted(C):print(k,C[k])
assert C['protected prefix carry controls'] and C['nonempty star constraints']
print('PASS: exact prefix/ideal controls and endpoint constants; no H2 closure certified')
