"""Exact optional gap searches with resource-open exits. See README for termination proof."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,prod
from functools import lru_cache
import json

@lru_cache(None)
def prime(n):
    return n>=2 and (n==2 or n%2!=0 and all(n%d for d in range(3,isqrt(n)+1,2)))

def U(m):return F(10*(m+1)**2+16*(m+1)+24,2**m)

def bound(L,g):
    m=1
    while 2*L*U(m)>=g:m+=1
    return 2**m

class Resource(Exception):pass

def extend_support(S,vals,s):
    S=set(S)
    for n in vals:
        assert n>0
        for p in S:
            while n%p==0:n//=p
        if n==1:continue
        if len(S)>=s:return None
        d=2
        while n>1:
            if len(S)>=s:return None
            if d*d>n:S.add(n);break
            if d>1_000_000:raise Resource('FACTOR_TRIAL_LIMIT')
            if n%d==0:
                S.add(d)
                while n%d==0:n//=d
            d+=1 if d==2 else 2
    return frozenset(S)

def candidates(R,lo,hi):
    if len(R)>20:raise Resource('ROOT_SUBSET_LIMIT')
    for k in range(len(R)+1):
        for ch in combinations(R,k):
            d=prod(ch);m=2
            while m*d<=hi+1:
                v=m
                while v*d<=hi+1:
                    p=v*d-1
                    if p>lo and p!=5 and prime(p):yield p,v,ch
                    v*=5
                m*=2

def run(L,s,limit=2**21,node_limit=30000):
    # All marked indices, no exemption cutoff in these numerical examples.
    stack=[(1,(),1,F(1),False,1,frozenset())]
    nodes=edges=multi=switches=leaf_marks=0;max_hi=0;max_q=1;min_g=L-1
    try:
      while stack:
        p,R,N,f,prev_unary,rprev,S=stack.pop();nodes+=1;max_q=max(max_q,p);g=L-f;min_g=min(min_g,g)
        if nodes>node_limit:raise Resource('NODE_LIMIT')
        hi=bound(L,g);max_hi=max(max_hi,hi)
        if hi>limit:raise Resource('NEXT_LABEL_BOUND')
        for q,m,ch in candidates(R,p,hi):
            f2=f*F(q+1,q)
            if f2>=L:continue
            RR=tuple(sorted((set(R)-set(ch))|{q}));NN=N*m
            r=2*prod(R)-N;rr=2*prod(RR)-NN
            is_switch=prev_unary and len(ch)==1 and ch[0]!=p
            vals=(r,rr) if not ch else (rprev,r,rr) if is_switch else ()
            SS=extend_support(S,vals,s)
            if SS is None:continue
            stack.append((q,RR,NN,f2,len(ch)==1,r,SS));edges+=1
            multi+=len(RR)>=2;switches+=is_switch;leaf_marks+=not ch
      return dict(L=str(L),s=s,status='CLOSED',nodes=nodes,edges=edges,max_label=max_q,max_bound=max_hi,multiroot_states=multi,switches=switches,leaf_marks=leaf_marks,delta=str(min_g/2))
    except Resource as ex:
      return dict(L=str(L),s=s,status='OPEN_RESOURCE_LIMIT',reason=str(ex),nodes=nodes,edges=edges,max_label=max_q,max_bound=max_hi)

if __name__=='__main__':
    cases=[(s,t) for s in (0,1,2) for t in ('5/4','4/3','3/2','2')]
    out=[]
    for s,t in cases:
        r=run(F(t),s);out.append(r)
    print(json.dumps(out,sort_keys=True,indent=2))
