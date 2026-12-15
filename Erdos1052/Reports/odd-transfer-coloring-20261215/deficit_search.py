#!/usr/bin/env python3
"""Exact ascending residual-deficit enumeration for the five source.
Requires check.py, cap_color.py and proved mandatory edges in PARENT61.md.
No probabilistic prime acceptance is used; small-divisor tests overcount.
"""
import sys
from math import prod, isqrt
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
import cap_color as C
import check as K

B=1000000
C.B=B
raw=C.closures()
K.COMP.pop(61); K.COMP[487]=(487,61,31)
K.COMP.pop(199); K.COMP[397]=(397,199)
K.COMP.pop(499); K.COMP[997]=(997,499)
K.FREE=(103,73,487,127,397,997); C.FREE=K.FREE
edges={q:p for r in K.COMP for p in K.COMP[r] for q in raw[p][0]}
C.G=G={p:(ch,t) for p,(ch,t) in raw.items()
       if all(q==p or q not in t or s in t for q,s in edges.items())}
assert len(raw)==7399 and len(G)==1036
C.LEAF={r:next(p for p in K.COMP[r] if not G[p][0]) for r in K.COMP}
forbidden=set(K.labels(tuple(K.COMP)))
small=tuple(p for p in range(2,500) if all(p%d for d in range(2,isqrt(p)+1)))
@lru_cache(maxsize=200000)
def possible_prime(p):
    return p>1 and p not in forbidden and p%3==1 and all(p==q or p%q for q in small)

def cases(X):
    Y=(5**X).bit_length()-1; R=F(5**X,2**Y)
    return [(five,k) for five,k in K.ownership(X)
            if any(l<=R<=u for l,u in C.band(five,False))]

def completion(X,rs,H,W,last):
    """Complete a closed partial five forest in ascending order of missing
    labels; rs excludes compulsory actual root 313. Krem decrements at
    every step, and all successor labels obey an exact integer bound.
    """
    Y=(5**X).bit_length()-1;T=F(2**(Y+1),5**X)
    f=K.abundance(set(G[313][1]).union(*(G[r][1] for r in rs)))
    stats=Counter(); solutions=[]
    @lru_cache(None)
    def visit(rs,H,W,f,last):
        stats['states']+=1
        k=Y-H
        if k<0 or f>=T:return
        # Telescoping includes 313 as a fixed root. Holds even on
        # composite formal labels that passed necessary tests.
        A=313*prod(rs)
        assert f==F(2**H*5**W,A)
        if not k:
            e=X+W
            if e>=41 and e%8==4 and all(K.strong_root(r) for r in rs) and 2*A==5**e+1:
                solutions.append((rs,e))
            return
        m=max(41,X+W);m+=(4-m)%8
        E=1+F(1,5**m);D=T/f
        assert D>=E
        if D==E:
            # The equality exponent is impossible when there is at
            # least one remaining vertex; e must be >=m+8.
            m+=8;E=1+F(1,5**m)
        assert D>E
        if f*(1+F(1,last+1))**k*E<T:
            stats['tail']+=1;return
        P=int(k*D/(D-E))
        if P<=last:return
        for mask in range(1<<len(rs)):
            J=1;rest=[]
            for i,r in enumerate(rs):
                if mask>>i&1:J*=r
                else:rest.append(r)
            for h in range(1,k+1):
                if h==k and any(not K.strong_root(r) for r in rest):continue
                z=2**h*J;w=0
                while z-1<=P:
                    p=z-1
                    if p>last and (h+w)%2==1 and possible_prime(p):
                        g=f*F(p+1,p)
                        if g<T and (h<k or K.strong_root(p)):
                            visit(tuple(sorted(rest+[p])),H+h,W+w,g,p)
                    w+=1;z*=5
    visit(tuple(sorted(rs)),H,W,f,last)
    visit.cache_clear()
    return stats,solutions

def prefix(X,five):
    """Enumerate the induced forest on labels <=B, then return all surviving
    root lists, exact dyadic and five charges. A subtree intersection
    would entail a shared ordinary leaf, so disjoint leaf masks suffice.
    """
    Y=(5**X).bit_length()-1;R=F(5**X,2**Y);T=2/R
    fixed=G[313][1]
    denied=set(K.labels((3,)+tuple(r for r in K.FREE if r not in five)))|fixed
    free={p:(ch,t) for p,(ch,t) in G.items() if not t&denied}
    leaves=[p for p,(ch,t) in free.items() if not ch]
    bits={p:1<<i for i,p in enumerate(leaves)}
    need={C.LEAF[r]:r for r in five}
    needbits=sum(bits[l] for l in need)
    opts={l:[] for l in leaves}
    for p,(ch,t) in free.items():
        ls=set(leaves)&t
        if any(l in ls and r not in t for l,r in need.items()):continue
        opt=(sum(bits[l] for l in ls),K.abundance(t),K.dyadic(t),
             K.charge(t),p,not K.strong_root(p))
        for l in ls:opts[l].append(opt)
    parents={p:[] for p in free}
    for p,(ch,t) in free.items():
        for q in ch:parents[q].append(p)
    best={}
    for p in sorted(free,reverse=True):
        best[p]=F(p+1,p)*max([F(1)]+[best[q] for q in parents[p]])
    @lru_cache(None)
    def bound(mask):
        return prod(best[l] for l in leaves if mask&bits[l])
    tail=[(1+F(1,B))**h for h in range(Y+1)]
    stats=Counter();surv=[]
    def dfs(mask,f,h,w,rs,needhigh):
        stats['states']+=1
        if h>Y or (h==Y and needhigh) or f>=T:
            stats['upper']+=1;return
        if f*bound(mask)*tail[Y-h]*C.H5<T:
            stats['lower']+=1;return
        if not mask:
            if f*tail[Y-h]*C.H5>=T:
                if h==Y and (needhigh or (e:=X+w)<41 or e%8!=4 or
                              626*prod(rs)!=5**e+1):return
                stats['surv']+=1;surv.append((rs,h,w))
            return
        l=next(l for l in leaves if mask&bits[l]);b=bits[l]
        if not b&needbits:dfs(mask^b,f,h,w,rs,needhigh)
        for m,g,hp,wp,p,nh in opts[l]:
            if m&mask==m:dfs(mask^m,f*g,h+hp,w+wp,rs+(p,),needhigh or nh)
    dfs((1<<len(leaves))-1,K.abundance(fixed),K.dyadic(fixed),K.charge(fixed),(),False)
    return stats,surv

if __name__=='__main__':
    possible=[(X,cases(X)) for X in range(1,33) if cases(X)]
    print('all color survivors X<=32:',possible,flush=True)
    assert [X for X,_ in possible]==[3,14,15,20,21]
    assert cases(3)==[((),0)] # only base subtree, e=4, incompatible
    for X in (list(map(int,sys.argv[1:])) if len(sys.argv)>1 else [14,15,20,21]):
        Y=(5**X).bit_length()-1
        for five,k in cases(X):
            if k<=24:
                st,so=completion(X,five,Y-k,K.charge(K.labels((313,)+five)),2)
                print('direct',X,five,dict(st),'terminal solutions',len(so),flush=True)
                assert not so
            else:
                st,surv=prefix(X,five)
                print('prefix',X,five,dict(st),flush=True)
                total=Counter()
                for i,(rs,h,w) in enumerate(surv):
                    u,so=completion(X,rs,h,w,B)
                    assert not so
                    total.update(u)
                    if (i+1)%500==0:print('completed prefixes',i+1,dict(total),flush=True)
                print('completed all',len(surv),'prefixes',dict(total),'terminal solutions 0',flush=True)
    print('Requested searches finished exactly.',flush=True)
