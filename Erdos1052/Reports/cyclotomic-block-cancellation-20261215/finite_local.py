#!/usr/bin/env python3
"""Exact rational practical thresholds; unbounded host exponents/charges."""
from fractions import Fraction as F
from math import isqrt
L_values=(1,2,4,8,16,32,64,100,128,256,512,1000)

def gap_table(limit,normalized):
    best=[F(1)]*(limit+1)
    for beta,gamma,lam0 in [(2,5,F(3,2)),(5,2,F(626,625))]:
        lams=(F(1),lam0,1/lam0) if normalized else (F(1),)
        for lam in lams:
            r=1/lam
            while r<1:r*=beta
            while r>=beta:r/=beta
            for j in range(1,limit+1):
                r*=gamma
                while r>=beta:r/=beta
                while r<1:r*=beta
                assert 1<r<beta
                best[j]=min(best[j],r-1,1-r/beta)
    for j in range(2,limit+1):best[j]=min(best[j],best[j-1])
    return best

def thresholds(delta):
    K=3
    while F(8,2**K)>=delta/2:K+=1
    B=4
    while True:
        q=5;w=0
        while q<=B+1:q*=5;w+=1
        S=F(2,B-1)*(2*(w+1)+F(5,4))
        if S<delta/(2+delta):break
        B*=2
    return K,B

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def leaves(B):
    result=[];x=2
    while x<=B+1:
        y=x
        while y<=B+1:
            p=y-1
            if p==3 or (p>5 and p%3==1 and prime(p)):
                result.append(p)
            y*=5
        x*=2
    assert len(result)==len(set(result))
    return sorted(result)

pair=gap_table(2*max(L_values),False)
single=gap_table(max(L_values),True)
print("L  pairK pairB pairAnchors  singleK singleB singleNonbaseAnchors")
bounds=[]
for L in L_values:
    K,B=thresholds(pair[2*L]);A=len(leaves(B))
    k,b=thresholds(single[L]);ls=leaves(b)
    n=len([p for p in ls if p not in (3,79)])
    assert 3 in ls and 79 in ls
    print(L,K,B,A,k,b,n)
    bounds.append((L,n))
assert bounds[-1]==(1000,27)
assert max(thresholds(single[L])[0] for L in L_values)<=19
print("largest single-packet leaf pool:",leaves(thresholds(single[1000])[1]))
print("binary total charge lower envelope; T=tau(a), n=T-1")
for T in (2,4,8,16,32,64,128,256):
    N=T-1
    old=0
    LB=N
    for L,c in bounds:
        LB+=(L-old)*max(0,N-c)
        old=L
    print(T, LB)
print("All comparisons exact. No source exponent cutoff.")

# Refine using every eligible prime leaf through M and the analytic tail
# beyond M, never truncating actual forest size. For binary min q>100 use
# one-sided exact gaps and the stronger actual normalizing error.
M=10**8
all_leaves=leaves(M)
w=0
while 5**(w+1)<=M+1:w+=1
S_tail=F(2,M-1)*(2*(w+1)+F(5,4))
# prefix of leaf list is necessary if all larger leaf paths cannot supply d
def required_prefix(d):
    assert d>0
    bound=d/(1+d)
    assert S_tail<bound
    t=S_tail;n=len(all_leaves)
    for p in all_leaves[::-1]:
        if t+F(2,p-1)>=bound:break
        t+=F(2,p-1);n-=1
    assert t<bound
    return all_leaves[:n]

print("refined exact anchor counts: L pairK maxLeaf count singleK maxLeaf nonbaseCount")
for L in L_values:
    K,_=thresholds(pair[2*L]);A=required_prefix(pair[2*L]/2)
    k,_=thresholds(single[L]);B=required_prefix(single[L]/2)
    print(L,K,max(A),len(A),k,max(B),len([p for p in B if p not in (3,79)]))

# Binary min q>100. Types: nonsquarefree, squarefree mu=+1, mu=-1.
# Only S/lam>1 allowed since lower representatives are separated from one.
# For charge w<=1000 either the packet is impossible, or it consumes one
# leaf from required_prefix. A single leaf token can be used at most once.
err=F(4,2**101)
costs={}
low_counts=[]
for typ,lam in enumerate([F(1),F(3,2),F(2,3)]):
    r=1/lam
    while r<1:r*=2
    while r>=2:r/=2
    accepted=0; union=set()
    for j in range(1,1001):
        r*=5
        while r>=2:r/=2
        if typ and j<2:continue
        assert 1-r/2>err and r>1
        # Exact F >= r/(1+err); actual packet F < 3/2.
        if r>=F(3,2)*(1+err):continue
        d=r-1-2*err
        A=required_prefix(d)
        accepted+=1
        for p in A:
            if p in (3,79):continue
            union.add(p)
            costs.setdefault(p,[1001]*3)[typ]=min(costs.get(p,[1001]*3)[typ],j)
        if j in L_values:pass
    low_counts.append(len(union))
    print("type",typ,"admissible charge controls",accepted,"leaf union",sorted(union))
print("binary leaf cost table (1001 means no saving):")
for p,cs in sorted(costs.items()):print(p,*cs)
print("type-specific low charge counts",low_counts,"joint count",len(costs))
# Each leaf can give at most one saving; integer DP respecting packet counts.
def saving(n):
    dp={(0,0,0):0}
    for cs in costs.values():
        nxt=dp.copy()
        for st,val in dp.items():
            for typ,c in enumerate(cs):
                if c==1001 or st[typ]>=n[typ]:continue
                z=list(st);z[typ]+=1;z=tuple(z)
                nxt[z]=max(nxt.get(z,0),val+1001-c)
        dp=nxt
    return max(dp.values())
D=sum(1001-min(cs) for cs in costs.values())
print("uniform savings",D)
print("unconditional odd binary X lower bound: max(0, 1001*(tau(a)-1)-%d)"%D)
for r in range(1,9):
    n=(0,2**(r-1)-1,2**(r-1))
    print("squarefree rank",r,"X lower",1001*(2**r-1)-saving(n))
