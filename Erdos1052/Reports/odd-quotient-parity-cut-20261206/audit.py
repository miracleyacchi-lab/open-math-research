from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod, gcd
from sympy import factorint
import json

@lru_cache(None)
def fac(x): return {int(p): int(e) for p,e in factorint(x).items()}
def ab(A): return prod((F(p+1,p) for p in A), start=F(1))
def val(x,p):
    e=0
    while x%p==0: x//=p; e+=1
    return e
@lru_cache(None)
def tree(p):
    parent={}; children={}
    def walk(v,pa):
        if v in parent: raise ValueError('duplicate')
        parent[v]=pa; fs=fac(v+1); cs=[r for r in fs if r not in (2,5)]
        if any(fs[r]!=1 for r in cs): raise ValueError('repeated child')
        children[v]=cs
        for c in cs: walk(c,v)
    walk(p,None)
    return parent,children

def subsets(xs):
    xs=list(xs)
    for k in range(len(xs)+1): yield from combinations(xs,k)

counts=Counter(); examples=[]
def check(beta,m,q,roots,Q):
    gamma=7-beta; n=m*q; d=n-m; par={}; ch={}
    for r in roots:
        pp,cc=tree(r)
        if set(par)&set(pp): return
        par.update(pp); ch.update(cc)
    S=set(par)
    if not S or len(S)>13 or ab(S)>=2: return
    b={p:val(p+1,beta) for p in S}; c={p:val(p+1,gamma) for p in S}
    assert sum(b.values())<=d
    C=Q//prod(roots); assert C*prod(roots)==Q
    P={}
    for p in S:
        pp=p; s=set()
        while pp is not None: s.add(pp); pp=par[pp]
        P[p]=s
    t={p:sum(b[u] for u in P[p]) for p in S}
    M={p:prod(beta**b[u]*gamma**c[u] for u in S if p in P[u]) for p in S}
    for p in S: assert M[p]==p*ab(u for u in S if p in P[u])
    stats={}; exceptions=[]
    counts['local_forests']+=1; counts[f'base_{beta}_forests']+=1
    for aa in subsets(sorted(S)):
        A=frozenset(aa)
        if any(par[p] is not None and par[p] not in A for p in A): continue
        H=sum(b[p] for p in A); W=sum(c[p] for p in A)
        I=S-A; R=prod(p for p in I if par[p] not in I)
        F_A=ab(A); z=C*gamma**W*R
        assert z*beta**H==Q*F_A
        if H==0: continue
        k=(H-1)//m; s=H-k*m
        low=sum((-1)**j*beta**(j*m) for j in range(k+1))
        T=sum((-1)**j*beta**(j*m-H) for j in range(k+1,q))
        f=F(low,beta**H)
        assert F(Q,beta**H)==T+f and abs(f)<=F(1,beta)
        assert (f>0)==(k%2==0)
        delta=z-F(Q,beta**H); assert delta>0
        E=(beta==2 and H%(2*m)==0 and z==T)
        B=[v for v in A if not any(u in A for u in ch[v])]
        inv=sum(F(1,M[v]) for v in B)
        if E:
            r=q-H//m; Qr=(2**(m*r)+1)//(2**m+1)
            assert 0<r<q and r%2==1 and z==Qr
            assert F_A==F(1+F(1,2**(n-H)),1+F(1,2**n))
            assert F_A>1 and all(p>2**(n-H) for p in A)
            Qg=(2**(m*gcd(q,r))+1)//(2**m+1)
            assert gcd(Q,Qr)==Qg and Qg%C==0
            assert all(Qg%p==0 for p in roots if p not in A)
            if C>1 or len(A)<len(S): counts['nontrivial_exceptional_cuts']+=1
            exceptions.append(A); counts['exceptional_cuts']+=1
            if len(examples)<10: examples.append({'m':m,'q':q,'roots':list(roots),'A':sorted(A),'H':H,'r':r,'z':z})
        else:
            assert delta>= (F(1,2) if beta==2 else F(1))
            assert inv>(F(1,16) if beta==2 else F(1,8))*F(beta**H,beta**d)
            counts['regular_cuts']+=1
        stats[A]=E; counts['positive_charge_cuts']+=1
    for A,B in combinations(exceptions,2):
        assert A<=B or B<=A
        counts['exception_pair_checks']+=1
    assert len(exceptions)<=(q-1)//2
    for L in range(d+1):
        Z={p for p in S if M[p]*beta**(t[p]+L)>=beta**d}
        A=set().union(*(P[v] for v in Z)); pos={v for v in Z if b[v]>0}
        B=[v for v in pos if not any(u!=v and v in P[u] for u in pos)]
        A0=frozenset().union(*(P[v] for v in B))
        H=sum(b[p] for p in A); assert H==sum(b[p] for p in A0)
        K=2*L+(6 if beta==2 else 1)
        if B:
            v=max(B,key=lambda v:t[v])
            if not stats[A0]:
                assert H-t[v]<=K; counts['regular_one_path_checks']+=1
            else:
                if len(B)==1: assert H==t[v]
                else:
                    dels=[(v0,frozenset().union(*(P[w] for w in B if w!=v0))) for v0 in B]
                    assert sum(stats[A1] for v0,A1 in dels)<=1
                    v0,A1=next((v0,A1) for v0,A1 in dels if not stats[A1])
                    v1=max((w for w in B if w!=v0),key=lambda w:t[w])
                    assert sum(b[p] for p in A-(P[v0]|P[v1]))<=K
                    counts['exceptional_multifrontier_checks']+=1
                counts['exceptional_saturation_checks']+=1
            if beta==5: assert H-t[v]<=K
            else: assert H-max(sum(b[p] for p in P[u]|P[v]) for u in B for v in B)<=K
        counts['saturation_thresholds']+=1

for beta in (2,5):
    for n in range(3,31):
        for m in range(1,n//3+1):
            if n%m or n//m%2==0: continue
            q=n//m; Q=(beta**n+1)//(beta**m+1); counts['quotient_inputs']+=1
            roots=[]
            for p,k in fac(Q).items():
                if p in (2,5) or k!=1: continue
                try: tree(p)
                except ValueError: continue
                roots.append(p)
            for R in subsets(roots):
                if R: check(beta,m,q,R,Q)

# Independently exhaust the arithmetic parity rounding, including non-prime shapes.
for beta in (2,5):
    for m in range(1,13):
        for q in range(3,32,2):
            n=m*q; d=n-m; Q=(beta**n+1)//(beta**m+1)
            assert Q==sum((-1)**j*beta**(j*m) for j in range(q))
            for H in range(1,d+1):
                den=beta**H; floor=Q//den; z=floor+1
                if z%2!=(1 if beta==2 else 0): z+=1
                gap=F(z*den-Q,den)
                exceptional=beta==2 and H%(2*m)==0
                if exceptional:
                    assert z==(2**(n-H)+1)//(2**m+1)
                    assert gap==F(1,2**m+1)*(1-F(1,2**H))
                else: assert gap>=(F(1,2) if beta==2 else 1)
                counts['independent_parity_rounding_checks']+=1
            if beta==2:
                for r in range(1,q,2):
                    Qr=(2**(m*r)+1)//(2**m+1)
                    assert gcd(Q,Qr)==(2**(m*gcd(q,r))+1)//(2**m+1)
                    counts['quotient_gcd_checks']+=1
                # Convexity verified by rational cross multiplication of exact exceptional target ratios.
                for H1 in range(2*m,d+1,2*m):
                    for H2 in range(2*m,H1+1,2*m):
                        for HI in range(0,H2,2*m):
                            HU=H1+H2-HI
                            if HU>d: continue
                            g=lambda h: F(1)+F(1,2**(n-h))
                            assert g(H1)*g(H2)<g(HI)*g(HU)
                            counts['convexity_grid_checks']+=1
for L in range(1001):
    assert 2**(L+7)>=16*(2*L+8)
    assert 5**(L+2)>8*(2*L+3)
    counts['explicit_bound_checks']+=2
print(json.dumps({'status':'PASS','scope':'local source quotient forests n<=30 and <=13 vertices, not H2 solutions; finite arithmetic controls','counts':dict(sorted(counts.items())),'exception_examples':examples},indent=2))
