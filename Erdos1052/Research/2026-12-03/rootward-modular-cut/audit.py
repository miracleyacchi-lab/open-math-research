"""Exact arithmetic regression controls; the README contains the general proof."""
from math import prod,isqrt
from itertools import combinations
from random import Random
import json

def factors(n):
    out=[]; d=2
    while d*d<=n:
        while n%d==0:
            out.append(d); n//=d
        d=3 if d==2 else d+2
    if n>1: out.append(n)
    return out

def val(n,b):
    assert n!=0
    n=abs(n); k=0
    while n%b==0: n//=b;k+=1
    return k

def closure(source):
    roots=[p for p in factors(source) if p not in (2,5)]
    seen=set(); nodes={}
    def visit(p):
        if p in seen: raise ValueError('repeated ordinary supply')
        seen.add(p); fac=factors(p+1)
        ch=[q for q in fac if q not in (2,5)]
        for q in ch: visit(q)
        nodes[p]=(fac.count(2),fac.count(5),tuple(ch))
    try:
        for p in roots: visit(p)
    except ValueError: return None
    return tuple(roots),nodes

def eval_cut(roots,nodes,cut):
    visible=set()
    def go(p):
        if p in cut:return -1
        visible.add(p); h,t,ch=nodes[p]
        return (2**h)*(5**t)*prod(go(q) for q in ch)-1
    z=prod(go(p) for p in roots)
    assert abs(z)<=prod(1+2**nodes[p][0]*5**nodes[p][1] for p in visible)
    assert z%2 and z!=0
    return z,visible

def check(roots,nodes,b,C,E,axis):
    original,_=eval_cut(roots,nodes,set())
    assert C*original==b**E+1
    count=0
    for H in sorted({n[axis] for n in nodes.values()}):
        if H<(3 if b==2 else 1) or H>E:continue
        cut={p for p,n in nodes.items() if n[axis]>=H}
        z,vis=eval_cut(roots,nodes,cut)
        assert (original-z)%(b**H)==0
        if b==2 and C==1:
            assert 3 in vis and nodes[3][:2]==(2,0)
        r=C*z-1
        assert r and val(r,b)>=H
        assert b**H<=abs(r)<=C*prod(1+2**nodes[p][0]*5**nodes[p][1] for p in vis)+1
        count+=1
    return count

def inverse(roots,nodes,b,C,E,axis):
    """Follow exact recovery tree along all assignments consistent with known low slots.
    Enumerates unknown high-valuation groups; records number of search nodes.
    This is a regression, not an enumeration of all H2 topologies.
    """
    low=3 if b==2 else 1
    known={p:n[axis] for p,n in nodes.items() if n[axis]<low}
    unknown=set(nodes)-set(known)
    calls=0; found=False; leaves=0
    def rec(known,unknown,lo):
        nonlocal calls,found,leaves
        calls+=1
        if calls>200000:raise RuntimeError('resource cap')
        nn={p:tuple(known[p] if k==axis else n[k] for k in range(3)) if p in known else n for p,n in nodes.items()}
        z,_=eval_cut(roots,nn,unknown)
        if not unknown:
            leaves+=1
            if C*z==b**E+1 and all(known[p]==nodes[p][axis] for p in nodes):found=True
            return
        r=C*z-1
        # A zero is outside the anchored invariant; refuse to certify it.
        assert r!=0
        hi=val(r,b) # No input exponent cutoff.
        for v in range(lo,hi+1):
            for k in range(1,len(unknown)+1):
                for subset in combinations(sorted(unknown),k):
                    s=set(subset)
                    rec(known|{p:v for p in s},unknown-s,v+1)
    rec(known,unknown,low)
    assert found
    return calls,leaves

def main():
    out={'source_checks':{'binary':0,'five':0},'threshold_checks':{'binary':0,'five':0},'inverse_checks':[]}
    for b,es in [(2,range(1,33)),(5,range(1,15))]:
        for E in es:
            s=b**E+1; c=closure(s)
            if c is None:continue
            roots,nodes=c; axis=0 if b==2 else 1
            C=5**val(s,5) if b==2 else 2
            if b==2 and C==1:
                if 3 not in nodes:continue
                # This checks the anchor also for small actual closures, not just H2.
                parents=[p for p,n in nodes.items() if 3 in n[2]]
                if 3 not in roots and not (len(parents)==1 and parents[0] in roots and nodes[parents[0]][0]==1):continue
            key='binary' if b==2 else 'five'
            out['source_checks'][key]+=1
            out['threshold_checks'][key]+=check(roots,nodes,b,C,E,axis)
            if len(nodes)<=6 and sum(n[axis]>=(3 if b==2 else 1) for n in nodes.values())<=3 and all(n[axis]<=E for n in nodes.values()):
                calls,leaves=inverse(roots,nodes,b,C,E,axis)
                out['inverse_checks'].append([b,E,len(nodes),calls,leaves])
    rng=Random(1052); checks=0;anchorchecks=0
    # Abstract finite topologies with positive smooth multipliers; these are not claimed prime forests.
    for _ in range(1200):
        n=rng.randrange(1,20); ch=[[] for i in range(n)]; parents=set()
        for i in range(n-1):
            if rng.randrange(3):
                j=rng.randrange(i+1,n);ch[j].append(i);parents.add(i)
        roots=tuple(i for i in range(n) if i not in parents)
        nodes={i:(rng.randrange(1,10),rng.randrange(7),tuple(ch[i])) for i in range(n)}
        full,_=eval_cut(roots,nodes,set())
        for b,axis in [(2,0),(5,1)]:
            H=rng.randrange(1,10);cut={i for i,v in nodes.items() if v[axis]>=H}
            z,vis=eval_cut(roots,nodes,cut)
            assert (full-z)%(b**H)==0
            checks+=1
        # Attach a genuine 3-vertex (h=2,t=0) under an active h=1 vertex.
        # This only checks the +/-1 lemma on signed evaluation, not source primality.
        nodes[n]=(2,0,());nodes[n+1]=(1,0,(n,));roots+= (n+1,)
        H=rng.randrange(3,10);cut={i for i,v in nodes.items() if v[0]>=H}
        z,vis=eval_cut(roots,nodes,cut)
        assert n in vis and abs(z)>=3
        anchorchecks+=1
    out['relaxed_congruences']=checks;out['anchor_checks']=anchorchecks
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
