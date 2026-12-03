#!/usr/bin/env python3
"""Exact finite-state obstructions to a mixed unary ray with rational product 2.
No bound on ray length, source exponents, or actual prime sizes is used.
"""
import json
from collections import deque
from fractions import Fraction
from math import gcd, prod

LIMIT=10000
ANCHORS=(3,7,11,13)

def factor(n):
    ans={}; d=2
    while d*d<=n:
        while n%d==0:
            ans[d]=ans.get(d,0)+1;n//=d
        d=3 if d==2 else d+2
    if n>1:ans[n]=ans.get(n,0)+1
    return ans

def closure(R):
    fs=factor(R)
    if any(k!=1 or p in (2,5) for p,k in fs.items()):return None
    todo=list(fs);seen=set();f=Fraction(1)
    while todo:
        p=todo.pop()
        if p in seen:return None
        seen.add(p);f*=Fraction(p+1,p)
        if f>=2:return None
        for q,k in factor(p+1).items():
            if q not in (2,5):
                if k!=1:return None
                todo.append(q)
    return sorted(seen)

def live_nodes(edges):
    rev={s:[] for s in edges}
    for s,vs in edges.items():
        for v in vs:rev[v].append(s)
    out={s:len(vs) for s,vs in edges.items()}
    queue=deque(s for s,d in out.items() if d==0)
    removed=0
    while queue:
        s=queue.popleft();removed+=1
        for t in rev[s]:
            out[t]-=1
            if out[t]==0:queue.append(t)
    return {s for s,d in out.items() if d>0},removed

def remainders(R):
    ms=[];m=2
    while m<2*R:
        n=m
        while n<2*R:
            if n%3==2:ms.append(n)
            n*=5
        m*=2
    ms=sorted(ms)
    rs=[r for r in range(1,R,2) if gcd(r,R)==1]
    E={r:[(m*r-R,m) for m in ms if R<m*r<2*R] for r in rs}
    live,removed=live_nodes({r:[v for v,_ in vs] for r,vs in E.items()})
    return ms,len(rs),sum(map(len,E.values())),{r:[(v,m) for v,m in E[r] if v in live] for r in sorted(live)}

def graph(R,E,primes):
    Q=prod(primes)
    good=[x for x in range(Q) if gcd(x*(x+1),Q)==1]
    S={(r,x) for r in E for x in good if gcd(R*x-r,Q)==1}
    G={u:[(v,(m*u[1]-1)%Q) for v,m in E[u[0]] if (v,(m*u[1]-1)%Q) in S] for u in S}
    live,removed=live_nodes(G)
    return {'anchors':list(primes),'modulus':Q,'states':len(S),'edges':sum(map(len,G.values())),'remaining':len(live)},G,live

def cycle(G,live):
    """One directed cycle in the nonempty live part, for a diagnostic only."""
    s=min(live);path=[];idx={}
    while s not in idx:
        idx[s]=len(path);path.append(s)
        s=min(v for v in G[s] if v in live)
    return path[idx[s]:]

def main():
    rows=[]; invalid=0; candidates=0
    for R in range(3,LIMIT+1,2):
        if gcd(R,10)!=1:continue
        candidates+=1
        cl=closure(R)
        if cl is None:invalid+=1;continue
        ms,nr,ne,E=remainders(R);stages=[]
        for i in range(1,len(ANCHORS)+1):
            z,G,live=graph(R,E,ANCHORS[:i]);stages.append(z)
            if not live:break
        assert not live,(R,stages)
        rows.append({'R':R,'closure':cl,'multipliers':ms,'remainders':nr,'remainder_edges':ne,'live_remainders':len(E),'stages':stages})
    # The modular test is not asserted universally: retain a cycle at R=1219
    # (23*53, not an admissible finite-component root product).
    R=1219;ms,nr,ne,E=remainders(R);z,G,L=graph(R,E,ANCHORS)
    assert L and closure(R) is None
    cyc=cycle(G,L)
    witness=[]
    for i,(r,x) in enumerate(cyc):
        s,y=cyc[(i+1)%len(cyc)]
        M=next(m for v,m in E[r] if v==s and (m*x-1)%z['modulus']==y)
        witness.append([r,x,M,s,y])
    # A direct algebraic regression of the exact tail recurrence with
    # composite-labelled controls: actual primes are not assumed here.
    tests=0
    for p0 in range(3,36,2):
        for h1 in range(1,6):
            for t1 in range(3):
                for h2 in range(1,4):
                    for t2 in range(3):
                        M1=2**h1*5**t1;M2=2**h2*5**t2
                        p1=M1*p0-1;p2=M2*p1-1
                        assert Fraction(p1+1,p1)*Fraction(p2+1,p2)==Fraction(p0*M1*M2,p2)
                        assert Fraction(p2,M1*M2)==p0-Fraction(1,M1)-Fraction(1,M1*M2)
                        tests+=1
    out={'status':'ALL_ADMISSIBLE_FINITE_ROOT_PRODUCTS_EXCLUDED_UP_TO_10000',
         'limit':LIMIT,'candidates':candidates,'invalid_closures':invalid,'valid_closures':len(rows),
         'remainder_states':sum(r['remainders'] for r in rows),'remainder_edges':sum(r['remainder_edges'] for r in rows),
         'stages':[{ 'anchors':list(ANCHORS[:i+1]), 'tested':sum(len(r['stages'])>i for r in rows),
                     'states':sum(r['stages'][i]['states'] for r in rows if len(r['stages'])>i),
                     'edges':sum(r['stages'][i]['edges'] for r in rows if len(r['stages'])>i),
                     'excluded':sum(len(r['stages'])>i and r['stages'][i]['remaining']==0 for r in rows)} for i in range(4)],
         'telescoping_controls':tests,'relaxed_survivor':{'R':R,'graph':z,'cycle':witness,'valid_closure':False},'rows':rows}
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=='__main__':main()
