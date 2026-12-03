"""Terminating exact search (by the mathematical theorem in README).
The optional resource limits return OPEN, never a finite-gap certificate.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt,prod
import argparse,json

class ResourceLimit(Exception): pass

def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))

def child_factors(n):
    for r in (2,5):
        while n%r==0:n//=r
    out=[];d=3
    while d*d<=n:
        while n%d==0:n//=d;out.append(d)
        d+=2
    if n>1:out.append(n)
    return out

def low_states(B,T):
    ps=[p for p in range(3,B+1,2) if p!=5 and prime(p)]
    for n in range(len(ps)+1):
        for S in combinations(ps,n):
            R=set();F=Q(1);ok=True
            for p in S:
                cs=child_factors(p+1)
                if len(cs)!=len(set(cs)) or not set(cs)<=R:ok=False;break
                R.difference_update(cs);R.add(p);F*=Q(p+1,p)
            if ok and F<T:yield B,tuple(sorted(R)),F,0

def children(R,lo,hi):
    # Generate every possible label using its complete ordinary child subset.
    found=[]
    for k in range(len(R)+1):
        for S in combinations(R,k):
            d=prod(S);lim=(hi+1)//d
            a=2
            while a<=lim:
                z=a
                while z<=lim:
                    p=z*d-1
                    if p>lo and p!=5 and prime(p):found.append((p,S))
                    z*=5
                a*=2
    assert len(found)==len({p for p,_ in found})
    return sorted(found)

def search(B,K,T,max_nodes=None,max_label=None):
    assert B>=3 and K>=1 and T>1
    stack=list(low_states(B,T));nodes=edges=0;max_seen=0;min_gap=T
    initial=len(stack)
    try:
        while stack:
            lo,R,F,bad=stack.pop();nodes+=1;max_seen=max(max_seen,lo)
            if max_nodes is not None and nodes>max_nodes:raise ResourceLimit('nodes')
            g=T-F;min_gap=min(min_gap,g)
            # The next high label q, if greater than this threshold, gives
            # sum of reciprocals <=3K/(q-1)<g/(2T) for the entire extension.
            cut=1+6*K*T/g;hi=cut.numerator//cut.denominator
            if max_label is not None and hi>max_label:raise ResourceLimit('candidate bound')
            for p,S in children(R,lo,hi):
                f=F*Q(p+1,p)
                if f>=T:continue
                nr=tuple(sorted((set(R)-set(S))|{p}))
                nb=0 if sum(r>B for r in nr)<=1 else bad+1
                if nb>=K:continue
                stack.append((p,nr,f,nb));edges+=1
    except ResourceLimit as e:
        return {'status':'OPEN_RESOURCE_LIMIT','reason':str(e),'B':B,'K':K,'T':str(T),'nodes':nodes,'edges':edges,'initial':initial,'max_seen':max_seen}
    return {'status':'CLOSED','B':B,'K':K,'T':str(T),'nodes':nodes,'edges':edges,'initial':initial,'max_seen':max_seen,'min_gap':str(min_gap),'delta':str(min_gap/2)}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('B',type=int);ap.add_argument('K',type=int);ap.add_argument('T',type=Q)
    ap.add_argument('--max-nodes',type=int);ap.add_argument('--max-label',type=int);a=ap.parse_args()
    print(json.dumps(search(a.B,a.K,a.T,a.max_nodes,a.max_label),indent=2))
