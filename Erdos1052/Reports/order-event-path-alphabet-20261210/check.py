#!/usr/bin/env python3
from fractions import Fraction
from math import gcd, lcm, prod, isqrt
from collections import Counter, defaultdict, deque
import json, random

PS=(3,5,7,11,13,19,23,59,67,71)
HS=(1,3,9)

def graph(states,M):
    return {x:[((pow(2,h,M)*x-1)%M,h) for h in HS if (pow(2,h,M)*x-1)%M in states] for x in states}

def scc(G):
    # iterative Kosaraju, no recursion-limit or package dependence
    seen=set();order=[]
    for start in G:
        if start in seen:continue
        seen.add(start);stack=[(start,0)]
        while stack:
            x,i=stack[-1]
            if i==len(G[x]):stack.pop();order.append(x);continue
            stack[-1]=(x,i+1);y,_=G[x][i]
            if y not in seen:seen.add(y);stack.append((y,0))
    reverse={x:[] for x in G}
    for x,es in G.items():
        for y,h in es:reverse[y].append(x)
    lab={};n=0
    for start in reversed(order):
        if start in lab:continue
        lab[start]=n;stack=[start]
        while stack:
            x=stack.pop()
            for y in reverse[x]:
                if y not in lab:lab[y]=n;stack.append(y)
        n+=1
    good={lab[x] for x,es in G.items() for y,h in es if h!=1 and lab[x]==lab[y]}
    return {x for x in G if lab[x] in good},sum(h!=1 and lab[x]==lab[y] for x,es in G.items() for y,h in es)

def primary():
    M=1;S={0};rows=[]
    for p in PS:
        S={x+M*t for x in S for t in range(p) if (x+M*t)%p};M*=p
        n=len(S);S,e=scc(graph(S,M));rows.append((p,M,n,len(S),e))
    assert not S
    return rows

# Independent SCC-free certificate: a strict cyclic edge is precisely one
# whose target reaches its start. Group starts by target and BFS independently.
# Retain every state mutually reachable with a strict-cycle edge's start.
# For the largest intermediate stage, use independent iterative Tarjan-style
# pivot reachability with simultaneous reverse traversal.
def independent():
    M=1;S={0};rows=[]
    for p in PS:
        N=M*p
        # independent CRT lifting: enumerate new residue y, not quotient t
        inv=pow(M,-1,p)
        T={x+M*((y-x)*inv%p) for x in S for y in range(1,p)}
        G={x:[(y,h) for h in HS if (y:=(pow(2,h,N)*x-1)%N) in T] for x in T}
        R={x:[] for x in T}
        for x,es in G.items():
            for y,h in es:R[y].append(x)
        # Trim vertices with no predecessor/successor, then extract SCCs by
        # forward/reverse reachability in remaining graph. No Kosaraju order.
        alive=set(T);dout={x:len(G[x]) for x in T};din={x:len(R[x]) for x in T}
        todo=deque(x for x in T if not din[x] or not dout[x])
        while todo:
            x=todo.popleft()
            if x not in alive:continue
            alive.remove(x)
            for y,h in G[x]:
                if y in alive:
                    din[y]-=1
                    if not din[y]:todo.append(y)
            for y in R[x]:
                if y in alive:
                    dout[y]-=1
                    if not dout[y]:todo.append(y)
        good=set();edges=0
        while alive:
            s=min(alive)
            def reach(rev):
                out={s};todo=[s]
                while todo:
                    x=todo.pop()
                    es=R[x] if rev else [y for y,h in G[x]]
                    for y in es:
                        if y in alive and y not in out:out.add(y);todo.append(y)
                return out
            C=reach(False)&reach(True)
            e=sum(h!=1 and y in C for x in C for y,h in G[x])
            if e:good|=C;edges+=e
            alive-=C
        M=N;S=good;rows.append((p,M,len(T),len(S),edges))
    assert not S
    return rows

def factor(n):
    d={};p=2
    while p*p<=n:
        while n%p==0:d[p]=d.get(p,0)+1;n//=p
        p+=1 if p==2 else 2
    if n>1:d[n]=d.get(n,0)+1
    return d

def exact_tail(m):
    M=2**m;z=Fraction(0)
    for w in range(m+1):
        h=1
        while 2**h*5**w<=M:h+=1
        z+=Fraction(2,2**h*5**w)
    z+=Fraction(1,4*5**m)
    return 4*z

def tests():
    C=Counter();r=random.Random(10521210)
    for m in range(2,81):
        assert exact_tail(m)<=Fraction(8*m+9,2**m);C['tail']+=1
    for V in range(2,101):
      for X in range(0,9):
        m=64*(V*V+3*X+1)
        # Check polynomial/exponential inequality with exact integers,
        # without constructing 2^m at very large m (bit length suffices).
        assert (16*m+20).bit_length()+2*V*V+3 < m
        assert (16*m+20).bit_length()+V*V+3*X < m
        C['gap_margins']+=2
    for _ in range(3000):
        D=r.randrange(1,1000);e=r.randrange(1,10);N=r.randrange(0,2*D+1)
        T=Fraction(2*5**e,5**e+1);f=Fraction(N,D)
        if f<T:
            assert T-f>=Fraction(1,5*D*D);C['moving_gap']+=1
    # Exact AM-GM lower bounds on synthetic positive real ratios, using
    # integer power comparison instead of floating roots. Not UPNs.
    for _ in range(3000):
        a=r.randrange(2,65);R=r.randrange(1,10);U=[r.randrange(3,1000,2) for i in range(R)]
        P=prod(U);Cof=Fraction(2**a+1,P)
        if P>2**a+1 or R>a:continue
        k=a-R;d=2**k*((1+Fraction(1,2**a))*prod(Fraction(p+1,p) for p in U)-1)
        # d > (R/2)*2^((1-1/R)k) * Cof^(1/R)
        assert d**R>Fraction(R,2)**R*2**((R-1)*k)*Cof
        C['root_defect_profiles']+=1
        if R>=2:
            assert d**R>2**((R-1)*k);C['root_defect_high']+=1
    # All five known UPNs: actual source forest of unsplit prime powers,
    # and all root-last cuts (when a even) for binary source.
    for n in (6,60,90,87360,146361946186458562560000):
        F=factor(n);a=F[2];nums={p:p**f+1 for p,f in F.items()};supply={q:[p for p,z in nums.items() if z%q==0] for q in F if q!=2};
        assert prod(nums.values())==2*n
        roots=[q**F[q] for q,v in supply.items() if v==[2]]
        if a%2==0:
            assert all(x%4==1 for x in roots)
            for mask in range(1,1<<len(roots)):
                U=[x for i,x in enumerate(roots) if mask>>i&1];R=len(U);k=a-R
                assert k>=0
                d=2**k*((1+Fraction(1,2**a))*prod(Fraction(x+1,x) for x in U)-1)
                assert d.denominator==1
                assert d**R>Fraction(R,2)**R*2**((R-1)*k)*Fraction(2**a+1,prod(U))
                C['known_actual_root_cuts']+=1
        C['known_UPN']+=1
    return dict(sorted(C.items()))

if __name__=='__main__':
    a=primary();b=independent();assert a==b
    print(json.dumps({'heights':HS,'stages':a,'checks':tests()},sort_keys=True))
