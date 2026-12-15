#!/usr/bin/env python3
# Integer-grid exact two-color forest relaxation, no floating-point pruning.
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import prod,isqrt
import numpy as np
N=int(sys.argv[2]) if len(sys.argv)>2 and sys.argv[2].isdigit() else 1000000
B=int(sys.argv[1]) if len(sys.argv)>1 else 100000
XMIN=33
NEG=-10**8
POS=10**8

def closure_table(B,method=0):
    if method==0:
        spf=list(range(B+2))
        for p in range(2,isqrt(B+1)+1):
            if spf[p]==p:
                for j in range(p*p,B+2,p):
                    if spf[j]==j:spf[j]=p
        def prime(p):return spf[p]==p
        def factors(n):
            while n>1:
                p=spf[n];k=0
                while n%p==0:n//=p;k+=1
                yield p,k
    else:
        sieve=bytearray(b'\x01')*(B+2)
        sieve[:2]=b'\0\0'
        for p in range(2,isqrt(B+1)+1):
            if sieve[p]:sieve[p*p:B+2:p]=b'\0'*((B+1-p*p)//p+1)
        ps=[p for p in range(2,isqrt(B+1)+1) if sieve[p]]
        def prime(p):return sieve[p]
        def factors(n):
            for p in ps:
                if p*p>n:break
                if n%p==0:
                    k=0
                    while n%p==0:n//=p;k+=1
                    yield p,k
            if n>1:yield n,1
    raw={}
    for p in range(3,B+1,2):
        if p==5 or (p!=3 and p%3!=1) or not prime(p):continue
        ch=[];tree={p};ok=True
        for q,k in factors(p+1):
            if q in (2,5):continue
            if k!=1 or q not in raw or tree & raw[q][1]:ok=False;break
            ch.append(q);tree|=raw[q][1]
        if ok:raw[p]=(tuple(ch),frozenset(tree))
    return raw

@lru_cache(None)
def log_bounds(x):
    assert 1<=x<=2
    t=(x-1)/(x+1);z=t*t
    power=t;v=F(0);n=24
    for j in range(n):
        v+=2*power/(2*j+1);power*=z
    return v,v+2*power/((2*n+1)*(1-z))

def fl(x):return x.numerator//x.denominator
def ce(x):return -fl(-x)
def rnd(x):
    l,u=log_bounds(x);return fl(N*l),ce(N*u)

def run(B,method=0,reverse=False):
    raw=closure_table(B,method)
    fixed_roots=(3,313);fixed=set().union(*(raw[r][1] for r in fixed_roots))
    F3=prod(F(q+1,q) for q in raw[3][1]);F313=prod(F(q+1,q) for q in raw[313][1])
    comp=[103,73,487,127,397,997]+([] if "--old-mandatory" in sys.argv else [1279])
    required=set().union(*(raw[r][1] for r in comp))
    assert not fixed&required
    edges={q:p for p in required|fixed for q in raw[p][0]}
    # Because all fixed/required labels <=B, if their designated child
    # occurs in a free component, its mandated parent must occur in it too.
    free={p:(ch,t) for p,(ch,t) in raw.items() if not t&fixed and all(q not in t or s in t for q,s in edges.items())}
    leaves=sorted(set().union(*(set(l for l in t if not raw[l][0]) for ch,t in free.values())),reverse=reverse)
    need=set(l for l in required if not raw[l][0])
    assert need<=set(leaves)
    ids={l:1<<i for i,l in enumerate(leaves)};must=sum(ids[l] for l in need)
    tail=F(B+2,B);tailu=rnd(tail)[1]
    opts={ids[l]:[] for l in leaves}
    for p,(ch,t) in free.items():
        m=sum(ids[l] for l in leaves if l in t)
        f=prod(F(q+1,q) for q in t);lo,hi=rnd(f);assert hi-lo<=1
        for l in leaves:
            if m&ids[l]:opts[ids[l]].append((m,lo,hi))
    # DP returns two arrays indexed by sum of binary component lower logs:
    # maximum rounded TOTAL potential logarithm with tail credit per root,
    # minimum rounded TOTAL actual prefix logarithm. Both relaxations
    # can be from different covers, which only enlarges acceptance.
    @lru_cache(None)
    def dp(mask):
        if not mask:return np.array([0],dtype=np.int32),np.array([0],dtype=np.int32)
        x=mask&-mask
        poss=[]
        if not x&must:poss.append((0,0,0,dp(mask^x)))
        for m,l,u in opts[x]:
            if m&mask==m:
                child=dp(mask^m)
                poss.append((0,u+tailu,l,child)) # five color
                poss.append((l,u+tailu,l,child)) # binary color
        if not poss:return np.array([NEG],dtype=np.int32),np.array([POS],dtype=np.int32)
        w=max(k+len(c[0]) for k,_,__,c in poss)
        maxa=np.full(w,NEG,dtype=np.int32);mina=np.full(w,POS,dtype=np.int32)
        for k,u,l,(mx,mn) in poss:
            # Sentinels cannot accidentally reach nonnegative/finite region.
            sl=slice(k,k+len(mx))
            np.maximum(maxa[sl],np.where(mx>=0,mx+u,NEG),out=maxa[sl])
            np.minimum(mina[sl],np.where(mn<POS,mn+l,POS),out=mina[sl])
        return maxa,mina
    mx,mn=dp((1<<len(leaves))-1)
    # Large true-leaf paths and source correction
    w=0
    while 5**(w+1)<=B+1:w+=1
    S=F(2,B-1)*(2*(w+1)+F(5,4))
    assert S<F(1,2)
    largeu=rnd(1/(1-S))[1]
    eu=rnd(1+F(4,5**XMIN))[1]
    f3l,f3u=rnd(F3);f5l,f5u=rnd(F313);assert f3u-f3l<=1 and f5u-f5l<=1
    log2l,log2u=rnd(F(2))
    lower=log2l-f3u-f5u-largeu-eu
    upper=log2u-f3l-f5l
    good=np.flatnonzero((mx>=lower)&(mn<=upper))
    # Actual binary prefix lower log = f3l+k; upper <= f3l+k+
    # (#free roots+1) rounding. Each extending prefix root contributes
    # <=ln((B+2)/B); true new leaves <=ln(1/(1-S)); sources <=eu.
    length=len(leaves)+1+len(leaves)*tailu+largeu+eu
    bands=[]
    for k in good.tolist():
        lo=max(0,f3l+k);hi=min(log2u,f3l+k+length)
        if hi<lo:continue
        if bands and lo<=bands[-1][1]:bands[-1][1]=max(hi,bands[-1][1])
        else:bands.append([lo,hi])
    width=sum(u-l for l,u in bands)
    density=F(width,log2l)
    print('B,N,raw,free,leaves,DP masks,grid size,good,bands',B,N,len(raw),len(free),len(leaves),dp.cache_info().currsize,len(mx),len(good),len(bands),flush=True)
    print('thresholds,tail/round width,grid total width',lower,upper,length,width,flush=True)
    print('density upper',float(density),'exact',density,flush=True)
    print('bands',bands if len(bands)<=100 else bands[:15],flush=True)
    return bands,density
if __name__=='__main__':
 run(B,1 if '--independent' in sys.argv else 0,'--reverse' in sys.argv)
