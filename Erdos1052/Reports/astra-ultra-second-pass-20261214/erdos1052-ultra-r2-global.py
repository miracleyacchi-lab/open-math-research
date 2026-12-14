"""Exact rational/integer regression controls; standard Python 3.10+ (not -O).
Only the first five cases are actual unitary perfect numbers.
"""
from fractions import Fraction as R
from itertools import product
from collections import Counter
from math import prod, gcd
from random import Random

cases=[
    [(2,1),(3,1)],
    [(2,2),(3,1),(5,1)],
    [(2,1),(3,2),(5,1)],
    [(2,6),(3,1),(5,1),(7,1),(13,1)],
    [(2,18),(3,1),(5,4),(7,1),(11,1),(13,1),(19,1),(37,1),(79,1),(109,1),(157,1),(313,1)]
]
counts=Counter()

def vp(n,p):
    m=0
    while n%p==0:
        m+=1;n//=p
    return m

def profile(f,mat):
    # mat[q][i] contains v_q(x_i+1); q indexes a column of the proof.
    k=len(f)
    fresh=[[z>sum(line[:i]) for i,z in enumerate(line)] for line in mat]
    ratio=[[R(f[q],z) if fresh[q][i] else R(1) for i,z in enumerate(line)]
           for q,line in enumerate(mat)]
    ends={}
    inv=R(0); weights=R(0)
    for j in range(k):
        peak=[R(1)]*k
        choices=[]
        for s in range(k-j):
            peak=[max(peak[q],ratio[q][j+s]) for q in range(k)]
            w=sorted(peak,reverse=True)[s]
            assert sum(z>w for z in peak)<=s and w>=1
            choices.append((2**s*w,s,w))
            counts["order_statistics"]+=1
        h,s,w=min(choices)
        d=1
        while 3*2**d<4*w:d+=1
        e=j+s+d
        assert e>j+s and 3*2**(e-j-s)>=4*w
        t=R(1,2**(e-j))
        assert t>=R(3,8)/h
        inv+=1/h;weights+=t
        ends.setdefault(e,[]).append(t)
    overflow=sum((sum(z) for e,z in ends.items() if e>=k),R(0))
    assert overflow<1
    for e,z in ends.items():
        assert sum(z)<2*max(z)
        counts["endpoint"]+=1
        if len(z)>1:counts["collision"]+=1
    assert weights>=R(3,8)*inv
    # For every number of exceptions, choose worst offending columns.
    gt=[]
    for q,line in enumerate(mat):
        gt.append(max([R(1)]+[R(sum(line[i:]),(k-i)*z) for i,z in enumerate(line) if fresh[q][i]]))
    for s,g in enumerate(sorted(gt,reverse=True)):
        assert inv>=sum(R(1,(k-j+1)*2**s)/g for j in range(k-s))
        counts["suffix_average"]+=1
    return inv

def known(c):
    xs=sorted((p**f,p,f) for p,f in c)
    x,p,f=zip(*xs);k=len(x)
    P=[prod(x[:j]) for j in range(k+1)]
    A=[prod(t+1 for t in x[:j]) for j in range(k+1)]
    E=[2*y-z for y,z in zip(P,A)]
    assert E[-1]==0 and min(E[:-1])>0
    mat=[[vp(z+1,q) for z in x] for q in p]
    assert all(sum(line)==f[i]+(p[i]==2) for i,line in enumerate(mat))
    inv=profile(f,mat)
    # c=ln(8/7)<1/7; exp(-y)>=1-y for y>=0. A stronger exact check.
    assert (2*P[k]).bit_length()+8<=9*2**k*(1-R(3,224)*inv)
    for j in range(k):
        for e in range(j+1,k):
            selected={}
            for u in range(e,k):
                w=max(range(j,e),key=lambda h:mat[u][h])
                if mat[u][w]>sum(mat[u][:w]): selected[u]=w
            for i in range(j,e):
                if i in selected.values():continue
                early=prod(p[u]**mat[u][i] for u in range(e))
                assert E[e]%early==0
                bad=prod(p[u]**mat[u][i] for u in range(e,k) if mat[u][i]<=sum(mat[u][:i]))
                assert gcd(A[i],x[i]+1)%bad==0
                assert x[i]+1<=E[e]*prod(E[w]+E[w+1] for w in range(i,e))
                assert 2*P[j]<=2**(e-j)*prod(z*z for z in E[j:e+1])
                counts["unmatched"]+=1
            counts["windows"]+=1
    counts["known"]+=1

for c in cases:known(c)
# Exhaustive one-column test: discarded maxima include ties and nonrecords.
for line in product(range(4),repeat=6):
    for j in range(5):
        for e in range(j+1,6):
            w=max(range(j,e),key=lambda h:line[h])
            for i in range(j,e):
                if i==w and line[w]>sum(line[:w]):continue
                if line[i]>sum(line[:i]):
                    assert w>i and line[w]>=line[i]
                    counts["later_max"]+=1
            counts["synthetic_columns"]+=1
# Synthetic valuation arrays need not satisfy the full product balance.
gen=Random(1052)
for k in range(2,31):
    for _ in range(5):
        mat=[[gen.choice([0,0,0,1,1,2,4,9,31,42,217,1024]) for _ in range(k)] for _ in range(k)]
        for line in mat:
            if not any(line):line[-1]=1
        profile([sum(line) for line in mat],mat)
        counts["synthetic_profiles"]+=1
print(dict(sorted(counts.items())))
