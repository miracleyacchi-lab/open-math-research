#!/usr/bin/env python3
"""Exact finite regressions of reverse-state rigidity and high-chain gap algorithm.
The universal proof is in README.md; finite experiments are not the proof.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
from math import gcd, isqrt, prod
import json

@lru_cache(None)
def prime(n):
    return n>=2 and (n==2 or (n%2 and all(n%d for d in range(3,isqrt(n)+1,2))))

def strip(n, bases):
    m=1
    for ell in bases:
        while n%ell==0:
            n//=ell; m*=ell
    return n,m

def factors(n):
    n,_=strip(n,(2,5)); res=[]
    for d in range(3,isqrt(n)+1,2):
        if n%d==0:
            n//=d; res.append(d)
            if n%d==0:return None
            while n%d==0:n//=d
        if d*d>n:break
    if n>1:res.append(n)
    return tuple(res)

def subsets(xs):
    return (s for k in range(len(xs)+1) for s in combinations(xs,k))

def prefix(B):
    ps=tuple(p for p in range(3,B+1) if p!=5 and prime(p))
    for S in subsets(ps):
        roots=set(S); ok=True
        for p in S:
            ch=factors(p+1)
            if ch is None or not set(ch)<=roots:
                ok=False;break
            roots.difference_update(ch)
        if ok:
            yield S,tuple(sorted(roots)),prod((Q(p+1,p) for p in S),start=Q(1))

def multipliers(limit):
    x=2
    while x<=limit:
        z=x
        while z<=limit:
            yield z;z*=5
        x*=2

def gap_search(B,T,resource=200000):
    """Exact prefix tree, explicitly abort if resource limits reached."""
    initial=list(prefix(B)); stack=[(S,R,F,0) for S,R,F in initial if F<T]
    nodes=edges=0; max_q=0; max_bound=0; min_gap=T; best=(); max_depth=0
    while stack:
        S,R,F,last=stack.pop(); nodes+=1
        if nodes>resource:raise RuntimeError('OPEN: node cap')
        gap=T-F
        assert gap>0
        if gap<min_gap: min_gap=gap; best=S
        high=sum(p>B for p in S);max_depth=max(max_depth,high)
        U=1+4*F/gap; limit=U.numerator//U.denominator
        max_bound=max(max_bound,limit)
        if limit>10**9:raise RuntimeError('OPEN: integer bound too large for this regression')
        for C in subsets(R):
            if last and last not in C:continue
            c=prod(C)
            for M in multipliers((limit+1)//c):
                q=M*c-1
                if q<=max(B,last) or q==5 or not prime(q):continue
                f=F*Q(q+1,q)
                if f>=T:continue
                # A prime label q=M*c-1 is automatically new. C is its full ordinary child set.
                assert factors(q+1)==tuple(C)
                max_q=max(max_q,q);edges+=1
                stack.append((S+(q,),tuple(sorted(set(R)-set(C)|{q})),f,q))
    return dict(B=B,target=str(T),initial=len(initial),nodes=nodes,edges=edges,max_q=max_q,max_bound=max_bound,max_depth=max_depth,min_gap=str(min_gap),gap_certificate=str(min_gap/2),closest=list(best))

def periodic_tail(word):
    # s= sum 1/B_j of infinite repetition of word.
    B=prod(word);s=Q(0);P=1
    for m in word:
        P*=m;s+=Q(1,P)
    return s/(1-Q(1,B))

def normalization_controls():
    # Rational periodic tails are arithmetic test cases, not prime sequences.
    # Insert a preperiod to create nontrivial smooth parts of denominators.
    controls=coprime_controls=0
    rows=[((2,),(2,4,8)),((2,5),(2,4,10,20,50)),((2,3,7),(2,3,7,6,14))]
    for S,alphabet in rows:
        for k in (1,2,3):
            for word in product(alphabet,repeat=k):
                used=tuple(q for q in S if any(m%q==0 for m in word))
                if used!=S: continue
                pre=prod(q**3 for q in S)
                st=periodic_tail(word)
                initial=(1+st)/pre
                for p0 in (11,17,101):
                    A=Q(p0)-initial; U,D=A.numerator,A.denominator
                    Dc,Ds=strip(D,S)
                    p=p0; B=1; tail=initial
                    for m in (pre,)+word*8:
                        p=m*p-1; B*=m; tail=m*tail-1
                        assert 0<tail<=1 and tail==p-Q(U*B,D)
                        if B%(Ds*prod(S))==0:
                            r=Dc*p-U*B//Ds
                            assert tail==Q(r,Dc) and 1<=r<=Dc
                            assert all((r%q==0)==(p%q==0) for q in S)
                            if all(p%q for q in S):coprime_controls+=1
                            controls+=1
    return dict(normalized_states=controls,coprime_states=coprime_controls)

def graph_controls(limit=2000):
    # Each permissible target has at most one predecessor (with 2,5-coprime residues).
    # Reverse calculation on all target states; check with independently generated forward edges.
    states=edges=cycles=0; examples={}
    for D in range(1,limit+1):
        if gcd(D,10)!=1:continue
        V=set(r for r in range(1,D+1) if gcd(r,10)==1 and gcd(r,D)==1)
        rev={}
        for r in V:
            q,m=strip(r+D,(2,5));
            if q in V and m%2==0:
                rev[r]=(q,m)
        # Forward check every smooth multiplier in the relevant interval via enumeration.
        forward={}
        for r in V:
            for m in multipliers((2*D)//r):
                t=m*r-D
                if t in V:
                    assert t not in forward
                    forward[t]=(r,m)
        assert rev==forward
        states+=len(V);edges+=len(rev)
        # Backward functional graph; a cycle is not a prime trajectory.
        done=set(); c=0
        for r in V:
            path=set();x=r
            while x in rev and x not in done and x not in path:
                path.add(x);x=rev[x][0]
            if x in path:c+=1
            done|=path
        cycles+=c
        if D in (1,3,7,13,1219,1999):examples[str(D)]=dict(states=len(V),edges=len(rev),cycles=c)
    return dict(limit=limit,states=states,edges=edges,cycles=cycles,examples=examples)

if __name__=='__main__':
    # Mixed words with periodic rational tails not necessarily valid prime paths.
    print(json.dumps({'normalization':normalization_controls(),'graph':graph_controls(),'gap':[gap_search(B,T) for B in (3,7,13,19) for T in (Q(2),Q(5,4),Q(25,16),Q(125,64))]},indent=2))
