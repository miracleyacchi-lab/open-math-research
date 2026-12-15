"""Exact order and reachable cut controls; arithmetic tests, not H2 witness search."""
import sympy as sp
from collections import Counter
from math import prod
from itertools import product
from fractions import Fraction
C=Counter()
def add(a,b):
    a=dict(a)
    for i,z in b.items():a[i]=a.get(i,0)+z
    return {i:z for i,z in a.items() if z}
def mul(a,b):
    x={}
    for i,z in a.items():
        for j,t in b.items():x[i+j]=x.get(i+j,0)+z*t
    return {i:z for i,z in x.items() if z}
def val(a):return sum(v*5**i for i,v in a.items())
def norm(a):return sum(abs(v) for v in a.values())
def inspect(q):
    e=4*q;Q=(5**e+1)//626;L=int(sp.n_order(5,e))
    assert 0<L<e and (5**L-1)%e==0
    rows=[]
    def rec(p):
        f=sp.factorint(p+1);i=len(rows);rows.append(None)
        ch=[rec(int(r)) for r,k in f.items() if r not in (2,5) for _ in range(k)]
        rows[i]=(p,int(f.get(2,0)),int(f.get(5,0)),ch)
        return i
    roots=[rec(int(p)) for p,k in sp.factorint(Q).items() for _ in range(k)]
    if any(rows[i][0]%(2*e)!=1 for i in roots):return
    C['factored local packets']+=1
    H=sum(h for p,h,w,ch in rows);K=sum(w>0 for p,h,w,ch in rows);d=H-K
    G=set()
    def g(v):
        p,h,w,ch=rows[v]
        if p%(2*e)!=1:return
        G.add(v)
        for u in ch:g(u)
    for v in roots:g(v)
    boundary={v for v in G if not set(rows[v][3])<=G}
    for v in G-boundary:
        p,h,w,ch=rows[v];assert h==1 and w%L==0
        C['boundary-free row congruences']+=1
    for t in range(1,L+1):
        live=set();marked=set()
        def vis(v):
            p,h,w,ch=rows[v]
            if w>=t:return
            live.add(v)
            if w:marked.add(v)
            for u in ch:vis(u)
        for v in roots:vis(v)
        assert marked<=set(range(len(rows)))-G|boundary
        order=sorted(marked,key=lambda v:rows[v][2]);b=len(order)
        assert t<=(d+5)*2**b
        def polys(v,selected):
            p,h,w,ch=rows[v]
            if v not in live or (w and v not in selected):return {0:-1}
            a={w:2**h}
            for u in ch:a=mul(a,polys(u,selected))
            return add(a,{0:-1})
        S=0
        for j in range(b+1):
            P={0:626}
            for v in roots:P=mul(P,polys(v,set(order[:j])))
            mod=rows[order[j]][2] if j<b else t
            assert (val(P)-1)%5**mod==0 and (val(P)-1)!=0
            assert norm(P)<=626*3**(d+j)
            assert abs(val(P)-1)<5**(S+d+j+5)
            if j<b:
                assert mod<=S+d+j+4
                S+=mod
            C['reachable signed prefixes']+=1
        U=add(P,{0:-1});r=[];last=0;runs=[]
        for i in range(t):
            c=U.get(i,0);assert (last-c)%5==0
            last=(last-c)//5;assert last%2
            if i==0 or c:runs.append(1)
            else:assert r[-1]==5*last;runs[-1]+=1
            r.append(last)
        assert sum(5**k-1 for k in runs)<=4*sum(map(abs,r))<=norm(U)
        C['protected prefix carries']+=1
for q in (3,7,11,13):inspect(q)
# Elementary inequality controls for constants.
assert 627<5**5
assert 313<sum(Fraction(6**k,sp.factorial(k)) for k in range(18))
assert Fraction(14,10)*30**6*141*2<10**12 and 141**2>3**9
for X in (1,33,100,10000):
    assert 12*X < (4*X+4)**2
# Exact synthetic order-interval projection identities are checked only on true local packet factors;
# analytic logarithmic-form theorem is separately cited.
for k in C:print(k,C[k])
assert C['factored local packets'] and C['protected prefix carries']
print('PASS: control identities; no absolute X bound')
