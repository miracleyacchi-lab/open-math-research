#!/usr/bin/env python3
"""Independent reconstruction: trial prime list, fraction-free closure checks,
repeated remainder deletion, A=R*p-r residues, topological indegree test.
Does not import audit.py or trust its state pruning.
"""
import json
from collections import deque
from math import gcd,isqrt,prod
from pathlib import Path

raw=json.loads(Path('verification.json').read_text())
LIMIT=10000
prime=[True]*(LIMIT+2);prime[0]=prime[1]=False
for p in range(2,isqrt(LIMIT+1)+1):
    if prime[p]:
        for v in range(p*p,LIMIT+2,p):prime[v]=False
plist=[p for p,v in enumerate(prime) if v]

def ordinary_divisors(n):
    ans=[]
    while n%2==0:n//=2
    while n%5==0:n//=5
    for p in plist:
        if p in (2,5):continue
        if p*p>n:break
        if n%p==0:
            n//=p
            if n%p==0:return None
            ans.append(p)
    if n>1:
        assert prime[n]
        ans.append(n)
    return ans

def close(R):
    roots=ordinary_divisors(R)
    if roots is None:return None
    seen=set();num=den=1
    q=deque(roots)
    while q:
        x=q.popleft()
        if x in seen:return None
        assert x not in (2,5) and prime[x]
        seen.add(x);num*=x+1;den*=x
        if num>=2*den:return None
        kids=ordinary_divisors(x+1)
        if kids is None:return None
        q.extend(kids)
    return sorted(seen)

def possible_multipliers(R):
    M=[]
    # alternative enumeration over powers of 5 first
    t=0;five=1
    while 2*five<2*R:
        h=1
        while five*(1<<h)<2*R:
            if (h+t)%2==1:M.append(five*(1<<h))
            h+=1
        five*=5;t+=1
    return sorted(M)

def remainder_edges(R,Ms):
    S={r for r in range(1,R) if r%2 and gcd(R,r)==1}
    edges={r:[(M,M*r-R) for M in Ms if 0<M*r-R<R] for r in S}
    for vs in edges.values():assert all(v in S for M,v in vs)
    n=len(S);ne=sum(map(len,edges.values()))
    # Fixed-point deletion: no removed remainder has an infinite walk.
    while True:
        K={r for r in S if any(v in S for _,v in edges[r])}
        if K==S:break
        S=K
    return n,ne,{r:[(m,v) for m,v in edges[r] if v in S] for r in S}

def check_graph(R,edges,anchors):
    Q=prod(anchors);RQ=R*Q
    # State A modulo RQ, rather than (r,p modulo Q).
    G={}
    for r in sorted(edges):
        for A in range(R-r,RQ,R):
            p=(A+r)//R
            if gcd(A,Q)==1 and all(p%ell not in (0,ell-1) for ell in anchors):
                G[A]=[]
    for A,adj in G.items():
        r=(-A)%R
        for M,v in edges[r]:
            B=M*A%RQ
            if B in G:
                assert (-B)%R==v
                adj.append(B)
    edges_count=sum(map(len,G.values()))
    # Independent DAG test: remove zero-indegree nodes rather than sinks.
    indeg={A:0 for A in G}
    for adj in G.values():
        for B in adj:indeg[B]+=1
    queue=deque(A for A,d in indeg.items() if not d);n=0
    while queue:
        A=queue.popleft();n+=1
        for B in G[A]:
            indeg[B]-=1
            if not indeg[B]:queue.append(B)
    return len(G),edges_count,n==len(G)

rows={z['R']:z for z in raw['rows']};assert len(rows)==len(raw['rows'])
invalid=valid=nc=nr_total=ne_total=0; stages=[0]*4; state_total=0; edge_total=0
for R in range(3,LIMIT+1,2):
    if gcd(R,10)>1:continue
    nc+=1;cl=close(R)
    if cl is None:
        invalid+=1;assert R not in rows
        continue
    valid+=1;z=rows[R];assert cl==z['closure']
    Ms=possible_multipliers(R);assert Ms==z['multipliers']
    nr,ne,edges=remainder_edges(R,Ms);nr_total+=nr;ne_total+=ne
    assert (nr,ne,len(edges))==(z['remainders'],z['remainder_edges'],z['live_remainders'])
    for i,expected in enumerate(z['stages']):
        ns,ned,dag=check_graph(R,edges,tuple(expected['anchors']))
        assert (ns,ned)==(expected['states'],expected['edges'])
        assert dag==(expected['remaining']==0)
        stages[i]+=1;state_total+=ns;edge_total+=ned
        assert dag==(i==len(z['stages'])-1)
    assert dag
assert nc==raw['candidates'] and invalid==raw['invalid_closures'] and valid==raw['valid_closures']==len(rows)
assert nr_total==raw['remainder_states'] and ne_total==raw['remainder_edges']
# Check the surviving relaxed cycle explicitly, not primality of any labels.
w=raw['relaxed_survivor'];R=w['R'];Q=w['graph']['modulus'];cyc=w['cycle'];assert close(R) is None
assert cyc
for i,(r,x,M,s,y) in enumerate(cyc):
    assert 0<r<R and r%2 and gcd(r,R)==1 and 0<s<R
    assert M in possible_multipliers(R) and s==M*r-R and y==(M*x-1)%Q
    assert gcd(x*(x+1),Q)==gcd(R*x-r,Q)==1
    assert (s,y)==tuple(cyc[(i+1)%len(cyc)][:2])
# R=1 degeneration: the strictly positive tail <=1 is integral,
# so it is one and every multiplier is 2. Check finite recurrences only.
controls=0
for p in plist:
    if p>1000:break
    if p in (2,5):continue
    r=2%p;order=1
    while r!=1:
        r=2*r%p;order+=1
        assert order<p
    assert (pow(2,order,p)*(p-1)+1)%p==0
    controls+=1
print(json.dumps({'status':'INDEPENDENT_MIXED_RAY_CERTIFICATE_ACCEPTED','candidates':nc,'invalid_closures':invalid,'valid_closures':valid,'remainder_states':nr_total,'remainder_edges':ne_total,'graph_states':state_total,'graph_edges':edge_total,'stage_checks':stages,'relaxed_cycle_edges':len(cyc),'periodic_compositeness_controls':controls},sort_keys=True,indent=2))
