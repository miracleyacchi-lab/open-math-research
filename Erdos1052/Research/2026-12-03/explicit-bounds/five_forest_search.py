"""Complete relaxed D5 enumeration at selected fixed X.
Composite labels with no prime divisor <=97 are allowed, so negative results
are rigorous necessary-condition exclusions, not positive primality claims.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import prod, isqrt
import json, sys
SMALL=tuple(p for p in range(2,98) if all(p%d for d in range(2,isqrt(p)+1)))
REQUIRED={1:(3,),2:(7,13),4:(79,157,313)}
ROOT={1:3,2:13,4:313}
def allowed_e(e,cls):
    return e>=41 and (e%2==1 if cls==1 else e%4==2 if cls==2 else e%8==4)
def search(X,cls):
    Y=(5**X).bit_length()-1
    R=Q(2**(Y+1),5**X)
    forced=REQUIRED[cls]; root=ROOT[cls]
    def v2(n):return (n&-n).bit_length()-1
    nodes=0; candidates=0; final=0; hits=[]; depth=[0]*(Y+1)
    def go(H,T,F,roots,last,idx,labels,bad):
        nonlocal nodes,candidates,final
        nodes+=1; depth[H]+=1
        left=Y-H
        if sum(v2(p+1) for p in forced[idx:])>left:return
        gap=R-F
        if gap<=0:return
        if not left:
            if idx!=len(forced):return
            final+=1
            e=X+T
            if allowed_e(e,cls) and 2*prod(roots)==5**e+1:
                hits.append(dict(e=e,labels=labels,roots=roots))
            return
        bound=R*(left+1)/gap
        pmax=(bound.numerator-1)//bound.denominator
        corr=R/(5**41+1)
        if gap>corr:
            bound=R*left/(gap-corr)
            pmax=min(pmax,bound.numerator//bound.denominator)
        if idx<len(forced):pmax=min(pmax,forced[idx])
        if pmax<=last:return
        avail=tuple(p for p in roots if p!=root)
        for k in range(len(avail)+1):
            for children in combinations(avail,k):
                rem=tuple(p for p in roots if p not in children)
                C=prod(children)
                for h in range(1,left+1):
                    z=(2**h)*C
                    if z-1>pmax:break
                    t=0
                    while z-1<=pmax:
                        p=z-1
                        if p>last and p>=3 and p!=5 and (p%3!=2 or (cls!=1 and bad==0)) and all(p==r or p%r for r in SMALL):
                            candidates+=1
                            F2=F*Q(p+1,p)
                            if F2<R:
                                idx2=idx+int(idx<len(forced) and p==forced[idx])
                                go(H+h,T+t,F2,tuple(sorted(rem+(p,))),p,idx2,labels+(p,),bad+int(p%3==2))
                        z*=5;t+=1
    go(0,0,Q(1),(),1,0,(),0)
    return dict(X=X,Y=Y,cls=cls,nodes=nodes,candidates=candidates,final=final,depth=depth,hits=hits)
if __name__=='__main__':
    for X in map(int,sys.argv[1:] or ['4']):
        for c in REQUIRED:
            r=search(X,c); print(json.dumps(r),flush=True)
