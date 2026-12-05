from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod
from collections import Counter
import json
from sympy import factorint

@lru_cache(None)
def fac(n):
    return {int(p):int(k) for p,k in factorint(n).items()}

def abundance(S):
    return prod((F(p+1,p) for p in S),start=F(1))

def val(n,p):
    k=0
    while n%p==0:
        n//=p;k+=1
    return k

def tree(p):
    parent={}; children={}
    def visit(q,par):
        if q in parent: raise ValueError('duplicate label')
        parent[q]=par
        ff=fac(q+1)
        cc=[r for r in ff if r not in (2,5)]
        if any(ff[r]!=1 for r in cc): raise ValueError('duplicate child')
        children[q]=cc
        for r in cc: visit(r,q)
    visit(p,None)
    return parent,children

counts=Counter()
def check(beta,n,roots):
    gamma=7-beta; Q=beta**n+1; par={}; ch={}
    for p in roots:
        pp,cc=tree(p)
        if set(par)&set(pp): return
        par.update(pp);ch.update(cc)
    S=set(par)
    if not S or len(S)>14 or abundance(S)>=2: return
    b={p:val(p+1,beta) for p in S};c={p:val(p+1,gamma) for p in S}
    if sum(b.values())>=n: return
    C=Q//prod(roots)
    assert C*prod(roots)==Q
    if beta==5: assert C%4==2
    else: assert C%2==1
    counts['accepted_forests']+=1
    counts[f'base_{beta}_forests']+=1
    paths={}
    for p in S:
        u=p;P=set()
        while u is not None: P.add(u);u=par[u]
        paths[p]=P
    t={p:sum(b[u] for u in paths[p]) for p in S}
    M={p:prod(beta**b[u]*gamma**c[u] for u in S if p in paths[u]) for p in S}
    for p in S:
        assert M[p]==p*abundance({u for u in S if p in paths[u]})
    kappa=F(1,24) if beta==2 else F(5,24)
    vertices=sorted(S)
    for mask in range(1,1<<len(S)):
        A={p for j,p in enumerate(vertices) if (mask>>j)&1}
        if any(par[p] is not None and par[p] not in A for p in A): continue
        I=S-A; R=prod(p for p in I if par[p] not in I)
        H=sum(b[p] for p in A);W=sum(c[p] for p in A);d=n-H
        m=C*gamma**W;delta=m*R-beta**d;rho=(m-beta**d-1)%(2*m)+1
        assert delta>=rho>0
        f=abundance(A)
        assert F(delta)==F(1,beta**H)+beta**d*(1+F(1,beta**n))*(f-1)
        B={p for p in A if not any(q in A for q in ch[p])}
        sm=sum(F(1,M[p]) for p in B)
        assert sm>(rho-F(1,beta**H))/(8*(1+F(1,beta**n))*beta**d)
        assert sm>kappa/beta**d
        counts['ancestor_cuts']+=1
        if len(B)==1:
            p=next(iter(B)); assert H==t[p]
            assert (p-1)*(rho*beta**H-1)<2*Q
            assert M[p]<(16 if beta==2 else 5)*beta**d
            counts['single_path_cuts']+=1
            if beta==5 and rho>=7 and d>=2:
                assert M[p]<beta**d;counts['strong_five_cuts']+=1
    for L in range(n+1):
        Z={p for p in S if M[p]*beta**(t[p]+L)>=beta**n}
        A=set().union(*(paths[p] for p in Z))
        positive={p for p in Z if b[p]>0}
        B={p for p in positive if not any(p!=q and p in paths[q] for q in positive)}
        A2=set().union(*(paths[p] for p in B))
        H=sum(b[p] for p in A)
        assert H==sum(b[p] for p in A2)
        D=H-max((t[p] for p in B),default=0)
        assert D<=(2*L+7 if beta==2 else 2*L+1)
        if B:
            assert len(B)<=D+1
            assert beta**D< F(1,kappa)*len(B)*beta**L
            counts['positive_frontier_cases']+=1
        counts['near_saturation_thresholds']+=1
        if L==0 and Z: counts['nonempty_L0_cases']+=1

for beta in (2,5):
    for n in range(1,25):
        ff=fac(beta**n+1)
        roots=[]
        for p,k in ff.items():
            if p in (2,5) or k!=1: continue
            try: tree(p)
            except ValueError: continue
            roots.append(p)
        for r in range(1,len(roots)+1):
            for R in combinations(roots,r): check(beta,n,R)
# Known exact balances; no new H2 solution.
for a,e in [(2,1),(6,1),(18,4)]:
    P=set()
    for beta,n in [(2,a),(5,e)]:
        for p in fac(beta**n+1):
            if p not in (2,5):
                pp,_=tree(p);assert not P.intersection(pp);P.update(pp)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    counts['known_exact_E_controls']+=1
for L in range(1001):
    assert 2**(L+8)>24*(2*L+9)
    assert 5*5**(L+2)>24*(2*L+3)
    counts['explicit_cutoff_checks']+=2
print(json.dumps({'status':'PASS','scope':'finite local source subsets, n<=24, <=14 labels; known E controls outside H2; not universal proof','counts':dict(sorted(counts.items()))},indent=2))
