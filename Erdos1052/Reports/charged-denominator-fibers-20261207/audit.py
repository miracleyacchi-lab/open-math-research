"""Exact finite regression for charged-root canonical fiber theorem.
No finite check is used to infer the unbounded pure-quotient classification.
"""
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm, prod
import json

@lru_cache(None)
def fac(n):
    out=[]
    p=2
    while p*p<=n:
        if n%p==0:
            k=0
            while n%p==0: n//=p; k+=1
            out.append((p,k))
        p=3 if p==2 else p+2
    if n>1: out.append((n,1))
    return tuple(out)

def val(n,p): return dict(fac(n)).get(p,0)
def ordinary(n): return tuple((p,k) for p,k in fac(n) if p not in (2,5))

def closure(n):
    supply=dict(ordinary(n)); pending=list(supply); seen=set()
    while pending:
        p=pending.pop()
        if p in seen: continue
        seen.add(p)
        for q,k in ordinary(p+1):
            supply[q]=supply.get(q,0)+k; pending.append(q)
    if any(k!=1 for k in supply.values()): return None
    return frozenset(seen)

@lru_cache(None)
def tree(p):
    C=closure(p)
    if C is None: raise ValueError('not a genuine tree')
    return C

def charge(S,p): return sum(val(q+1,p) for q in S)
def F(S): return prod((Fraction(p+1,p) for p in S),start=Fraction(1))

def roots_of(Q): return tuple(p for p,k in ordinary(Q))
def charged_roots(Q): return tuple(p for p in roots_of(Q) if charge(tree(p),5)>0)

@lru_cache(None)
def half_order(p):
    order=p-1
    for q,_ in fac(order):
        while order%q==0 and pow(2,order//q,p)==1: order//=q
    assert order%2==0
    return order//2

def hull(charged,c):
    g=lcm(*(half_order(p) for p in charged))
    if c:g=lcm(g,2*5**(c-1))
    return g

def candidates(g):
    if g<3: return {g} | ({3,5,7} if g==1 else {6})
    b=2**val(g,2); odd=g//b; primes=fac(odd)
    return {g,g*primes[0][0]} if b>=4 and len(primes)==1 and primes[0][0]>=5 else {g}

def e_excess_rec(r):
    children=[q for q,k in ordinary(r+1)]
    C=sum((e_excess_rec(q) for q in children),Fraction())
    return C+(charge(tree(r),5)+C)/r

def e_excess_paths(Q):
    S=closure(Q); parent={q:p for p in S for q,_ in ordinary(p+1)}
    ans=Fraction()
    for p in S:
        path=[p]
        while path[-1] in parent:path.append(parent[path[-1]])
        ans+=val(p+1,5)*(F(path)-1)
    return ans

counts={k:0 for k in ['binary_sources_tested','admissible_binary_sources','binary_hull_checks_X_ge_2','five_sources_tested','admissible_five_sources','exact_E_checks','derivative_checks','recovery_checks','proper_hull_reconstructions','source_LTE_checks','pure_quotient_checks']}
B={}; E={}; examples=[]
for a in range(1,33):
    Q=2**a+1; counts['binary_sources_tested']+=1; C=closure(Q)
    if C is None:continue
    B[a]=C; counts['admissible_binary_sources']+=1
    c=val(Q,5); X=c+charge(C,5); R=charged_roots(Q)
    assert c<=2
    if c:assert val(a,2)==1 and c==1+val(a,5)
    else:assert val(a,2)!=1
    counts['source_LTE_checks']+=1
    U=sum((e_excess_rec(r) for r in roots_of(Q)),Fraction())
    assert U==e_excess_paths(Q) and U.denominator==prod(R) and U<Fraction(39,100)
    counts['derivative_checks']+=1
    if X>=2:
        g=hull(R,c); assert g>=3 and a%g==0 and a//g%2==1
        assert a in candidates(g)
        G=closure(2**g+1); assert G is not None and G<=C
        assert charge(G,5)+val(2**g+1,5)==X
        assert charged_roots(2**g+1)==R
        if a>g:
            Q0=(2**a+1)//(2**g+1); S=closure(Q0)
            assert S is not None and charge(S,5)+val(Q0,5)==0
            assert F(S)==Fraction(1,1)*Fraction(2**g+1,2**g)/Fraction(2**a+1,2**a)
            assert charge(S,2)==a-g
            counts['pure_quotient_checks']+=1
        counts['binary_hull_checks_X_ge_2']+=1
for e in range(1,13):
    Q=5**e+1; counts['five_sources_tested']+=1; C=closure(Q)
    if C is None:continue
    E[e]=C; counts['admissible_five_sources']+=1
    U=sum((e_excess_rec(r) for r in roots_of(Q)),Fraction())
    assert U==e_excess_paths(Q) and U.denominator==prod(charged_roots(Q)) and U<Fraction(39,100)
    counts['derivative_checks']+=1

for a,C in B.items():
    for e,S in E.items():
        if C&S:continue
        P=C|S
        if (2**a+1)*(5**e+1)*prod(p+1 for p in P)!=2**(a+1)*5**e*prod(P):continue
        counts['exact_E_checks']+=1
        c=val(2**a+1,5); R2=charged_roots(2**a+1); R5=charged_roots(5**e+1); D=prod(R2+R5)
        W=sum(charge(tree(r),5) for r in R2+R5)
        assert e==W+c and W==charge(P,5)
        U=e_excess_paths(2**a+1)+e_excess_paths(5**e+1)
        assert U.denominator==D
        assert set(R2)==set(p for p,_ in fac(D))-set(roots_of(5**e+1))
        g=hull(R2,c); assert a in candidates(g)
        counts['recovery_checks']+=1
        if a>g:
            G=closure(2**g+1); P0=G|S; assert not G&S
            assert (2**g+1)*(5**e+1)*prod(p+1 for p in P0)==2**(g+1)*5**e*prod(P0)
            counts['proper_hull_reconstructions']+=1
        examples.append({'a':a,'e':e,'D':D,'c':c,'g':g,'W':W,'U':str(U),'binary_charged_roots':R2,'five_charged_roots':R5,'n':2**a*5**e*prod(P),'in_H2':False if e<41 else None})
assert {(x['a'],x['e']) for x in examples}=={(2,1),(6,1),(18,4)}
print(json.dumps({'status':'PASS','counts':counts,'examples':examples,'scope':'finite local checks and known exact balances; no H2 witness; not a universal proof'},indent=2,sort_keys=True))
