#!/usr/bin/env python3
from collections import Counter, deque
from fractions import Fraction
from math import isqrt, prod, gcd
import json

B=65537

def primes_to(n):
    s=bytearray(b'\1')*(n+1); s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]: s[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]
P=primes_to(B)
def factors(n):
    d={}
    for p in P:
        if p*p>n: break
        while n%p==0:d[p]=d.get(p,0)+1;n//=p
    if n>1:d[n]=d.get(n,0)+1
    return d

def ordinary(n):return {p:e for p,e in factors(n).items() if p not in (2,5)}
def closure_dfs(q):
    seen=set(); bad=False
    def walk(p):
        nonlocal bad
        if p in seen:bad=True;return
        seen.add(p)
        for r,e in ordinary(p+1).items():
            if e!=1:bad=True
            walk(r)
    walk(q)
    return seen,not bad

def closure_bfs(q):
    seen={q}; todo=deque([q]); counts=Counter({q:1})
    while todo:
        p=todo.popleft()
        for r,e in ordinary(p+1).items():
            counts[r]+=e
            if r not in seen:seen.add(r);todo.append(r)
    return seen,all(e==1 for e in counts.values())

# Finite q screen: no claim that survivors occur in complete solutions.
cores=[{7,13},{79,157,313}]
counts=Counter(); survivors=[[],[]]
for q in P:
    if q in (2,5) or q>=B or q%3!=2:continue
    counts['q_total']+=1
    C,ok=closure_dfs(q);assert (C,ok)==closure_bfs(q)
    if not ok:counts['duplicate_or_power']+=1;continue
    if 3 not in C or any(p!=q and p%3==2 for p in C):
        counts['mod3_collision']+=1;continue
    if prod(Fraction(p+1,p) for p in C)>=2:
        counts['abundance_collision']+=1;continue
    counts['intrinsic_survivor']+=1
    for i,K in enumerate(cores):
        if C&K:counts[f'fixed_core_collision_{i}']+=1;continue
        if prod(Fraction(p+1,p) for p in C|K)>=2:
            counts[f'combined_abundance_collision_{i}']+=1;continue
        survivors[i].append(q)
        if q%5 in (1,4):counts[f'trap_{i}']+=1
for i,qs in enumerate(survivors):counts[f'survivor_{i}']=len(qs)
# Two independent finite state checks, including x=4 only as initial child.
E={(x,h,(pow(2,h,5)*x-1)%5) for x in range(1,5) for h in (1,3)}
E={t for t in E if t[2] in (1,2,3)}
assert E=={(1,1,1),(1,3,2),(2,1,3),(3,3,3),(4,1,2),(4,3,1)}
# Exclude h=3 transition 3->3 above a bounded reset core by terminal trap.
D=E-{(3,3,3)}
for i in range(1,5):
    states={(i,0)}
    for _ in range(200):
        states={(y,n+(h==3)) for x,n in states for xx,h,y in D if xx==x}
        assert all(n<=2 for _,n in states)
# Independent potential proof: potential 4->0,1->1,2->2,3->2.
V={4:0,1:1,2:2,3:2}
assert all(V[y]>=V[x]+(h==3) for x,h,y in D)
# q first neutral edge, h even, x in {1,4} -> 3 if not composite.
for x in (1,4):
    for h in (0,2):
        y=(pow(2,h,5)*x-1)%5
        assert y==0 or y==3
# Direct source locks and c>=3 obstruction.
assert pow(2,10,41)==40 and pow(2,50,101)==100
assert (41+1)%3==(101+1)%3==0
assert factors(5**2+1)=={2:1,13:1} and factors(5**4+1)=={2:1,313:1}
assert closure_dfs(13)==({7,13},True)
assert closure_dfs(313)==({79,157,313},True)
assert closure_dfs(41)==({3,7,41},True)
# Synthetic modular obstruction: arbitrary long h=1+period paths then unit end.
from math import lcm
for mods in ((3,5),(3,5,7,11,13),(3,5,7,11,13,17,19,23,29,31)):
    M=prod(mods); h=1+lcm(4,*(q-1 for q in mods))
    x=1+2*M
    # Use residues directly to avoid explosive labels; integer recurrence exists.
    for _ in range(100):
        x=(pow(2,h,4*M)*x-1)%(4*M)
        assert x%M==1 and x%4==3
    x=(2*x-1)%(4*M)
    assert x%M==1 and x%4==1
print(json.dumps(dict(sorted(counts.items())),sort_keys=True))
print('transition_edges',sorted(E),'pruned_edges',sorted(D),'PASS')
