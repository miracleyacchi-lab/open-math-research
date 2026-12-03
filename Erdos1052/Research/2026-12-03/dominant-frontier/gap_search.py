"""Exact finite-prefix search for the bounded dominant-return class.
No gap is certified on a resource stop. The termination proof without such
limits is in README.md; this file computes optional small instances."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,prod
from functools import lru_cache
import json

@lru_cache(None)
def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))

def children_of(p):
    n=p+1
    for s in (2,5):
        while n%s==0:n//=s
    c=[];d=3
    while d*d<=n:
        while n%d==0:c.append(d);n//=d
        d+=2
    if n>1:c.append(n)
    return c

def subsets(xs):
    for k in range(len(xs)+1):yield from combinations(xs,k)

def good(R,p,C,K):
    D=4*(K+1)
    return (prod(R)//p)**D<=C**D*p

def low_states(B,T):
    for S in subsets([p for p in range(3,B+1,2) if p!=5 and prime(p)]):
        R=set();F0=F(1)
        for p in S:
            c=children_of(p)
            if len(c)!=len(set(c)) or not set(c)<=R:break
            R.difference_update(c);R.add(p);F0*=F(p+1,p)
        else:
            if F0<T:yield (B,tuple(sorted(R)),F0,0)

def candidates(R,lo,hi):
    found=[]
    for c in subsets(R):
        d=prod(c);lim=(hi+1)//d;u=2
        while u<=lim:
            v=u
            while v<=lim:
                p=d*v-1
                if p>lo and p!=5 and prime(p):found.append((p,c))
                v*=5
            u*=2
    assert len(found)==len({p for p,_ in found})
    return found

def run(B,C,K,T,limit=100_000,node_limit=100_000):
    stack=list(low_states(B,T));initial=len(stack);nodes=edges=0;min_g=T;max_p=B;multi_good=0
    while stack:
        lo,R,F0,bad=stack.pop();nodes+=1;max_p=max(max_p,lo);g=T-F0;min_g=min(min_g,g)
        h=1+6*K*T/g;hi=max(B,C*C+1,h.numerator//h.denominator)
        if (limit is not None and hi>limit) or (node_limit is not None and nodes>node_limit):
            return dict(B=B,C=C,K=K,T=str(T),status='OPEN_RESOURCE_LIMIT',nodes=nodes,edges=edges,max_label=max_p,bound=hi)
        for p,ch in candidates(R,lo,hi):
            f=F0*F(p+1,p)
            if f>=T:continue
            nr=tuple(sorted((set(R)-set(ch))|{p}));g0=good(nr,p,C,K);nb=0 if g0 else bad+1
            if nb>=K:continue
            multi_good+=int(g0 and sum(x>B for x in nr)>1)
            stack.append((p,nr,f,nb));edges+=1
    return dict(B=B,C=C,K=K,T=str(T),status='CLOSED',nodes=nodes,edges=edges,initial=initial,max_label=max_p,multi_good=multi_good,delta=str(min_g/2))

if __name__=='__main__':
    cases=[(3,1,1,'2'),(7,1,2,'2'),(13,1,2,'2'),(3,2,1,'2'),(7,2,2,'2'),(13,2,2,'2'),(3,1,1,'5/4'),(7,2,2,'25/16'),(3,7,1,'2'),(7,7,1,'2'),(3,7,2,'2'),(3,10,1,'5/4')]
    print(json.dumps([run(B,C,K,F(T)) for B,C,K,T in cases],sort_keys=True,indent=2))
