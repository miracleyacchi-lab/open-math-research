#!/usr/bin/env python3
"""Exact finite regressions; see PROOF.md for the all-index argument.
Requires SymPy. Synthetic trees need not have prime labels.
"""
from fractions import Fraction
from itertools import product
from math import prod, isqrt
import json, random
import sympy as sp

z=sp.Symbol('Z')

def valuation(x,p):
    x=abs(int(x)); assert x
    v=0
    while x%p==0:
        v+=1;x//=p
    return v

def tree_terms(tree):
    """Uncombined Laurent terms (coefficient, exponent of 5, mark sum)."""
    h,w,j,children=tree
    terms=[(2**h,w,j)]
    for child in children:
        terms=[(a*b,u+v,s+t) for a,u,s in terms for b,v,t in tree_terms(child)]
    terms.append((-1,0,0))
    return terms

def nodes(tree):
    yield tree
    for child in tree[3]:yield from nodes(child)

def label(tree):
    h,w,j,ch=tree
    return 2**h*5**w*prod(label(c) for c in ch)-1

def verify_forest(forest,n,q):
    ts=[t for root in forest for t in nodes(root)]
    J=sum(t[2] for t in ts);H=sum(t[0] for t in ts);N=len(ts)
    terms=[(1,0,0)]
    for root in forest:
        terms=[(a*b,u+v,s+t) for a,u,s in terms for b,v,t in tree_terms(root)]
    assert len(terms)<=2**N
    P=sp.Poly(sum(a*5**w*z**(J-j) for a,w,j in terms),z,domain=sp.ZZ)
    assert int(P.eval(1))==prod(label(root) for root in forest)
    assert P.as_expr().subs(z,0)%2==(1 if J==0 else 0)
    assert sp.Poly(P.as_expr()-z**J,z,modulus=2).is_zero
    # Determinant of multiplication in Z[Z]/(Z^q+5^n): direct integer route.
    A=[[0]*q for _ in range(q)]
    for (k,),coeff in P.terms():
        for i in range(q):
            a,b=divmod(k+i,q);A[b][i]+=int(coeff)*(-5**n)**a
    res=int(sp.Matrix(A).det(method='bareiss'))
    assert res and res%2
    deltas=[q*w-n*j for a,w,j in terms]
    lo=min(deltas);hi=max(deltas)
    assert hi-lo<=sum(abs(q*t[1]-n*t[2]) for t in ts)
    assert n*J+lo>=0
    v=valuation(res,5)
    assert v>=n*J+lo
    assert abs(res)<=5**(n*J+hi)*2**(q*(H+N))
    assert abs(res)//5**v<=5**(hi-lo)*2**(q*(H+N))
    return res,prod(label(root) for root in forest)

def dirs(weights,n,Q):
    # exact pigeonhole on residue vectors; this is for small tests only.
    boxes={}
    for s in range(Q**len(weights)+1):
        rs=[(s*w)%n for w in weights]
        key=tuple(Q*r//n for r in rs)
        if key in boxes:
            old=boxes[key];q=s-old
            js=[(q*w+n//2)//n for w in weights]
            assert all(j>=0 and Q*abs(q*w-n*j)<n for w,j in zip(weights,js))
            return q,js
        boxes[key]=s
    raise AssertionError('pigeonhole')

def closure(n):
    A=int(sp.cyclotomic_poly(2*n,z).subs(z,5));fac=sp.factorint(A)
    if any(v!=1 for p,v in fac.items() if p!=2):return None
    roots=sorted(int(p) for p in fac if p not in (2,5))
    seen=set();F=Fraction(1)
    def get(p):
        nonlocal F
        if p in seen:raise ValueError('duplicate')
        seen.add(p);F*=Fraction(p+1,p)
        fs=sp.factorint(p+1)
        if any(v!=1 for q,v in fs.items() if q not in (2,5)):raise ValueError('square')
        return int(fs.get(2,0)),int(fs.get(5,0)),0,[get(int(q)) for q in sorted(fs) if q not in (2,5)]
    try:forest=[get(p) for p in roots]
    except ValueError:return None
    if F>=2:return None
    ts=[t for root in forest for t in nodes(root)]
    c=int(fac.get(2,0))+sum(t[0] for t in ts);w=sum(t[1] for t in ts)
    D=int(sp.totient(2*n));t=(n+D-1)//D
    k=max((len(set(v[1] for v in nodes(root) if v[1]>0)) for root in forest),default=0)
    assert forest and all(label(r)==p for r,p in zip(forest,roots))
    assert A*F==2**c*5**w and w<=n and len(ts)<=c
    assert 4*A>=3*5**D and 5**(D-1)<prod(roots)
    assert n<(4*t*c)**(k+1)
    assert n<(16*(c+1))**(2*(k+1))
    return forest,roots,c,D,k

rng=random.Random(1052)
cnt=dict(synthetic_forests=0,laurent_norms=0,dirichlet=0,primitive_inputs=0,primitive_admitted=0,actual_root_resultants=0,exact_thresholds=0)
fixtures=[]
for i in range(150):
    n=rng.randint(2,14);q=rng.randint(1,8)
    def tree(depth=0):
        return rng.randint(1,3),rng.randint(0,6),rng.randint(0,3),[tree(depth+1) for _ in range(rng.randint(0,2) if depth<2 else 0)]
    forest=[tree() for _ in range(rng.randint(1,2))]
    verify_forest(forest,n,q);cnt['synthetic_forests']+=1;cnt['laurent_norms']+=1
for n in range(2,35):
    for k in range(1,4):
        weights=[rng.randint(1,n) for _ in range(k)]
        dirs(weights,n,4);cnt['dirichlet']+=1
for n in range(1,23):
    cnt['primitive_inputs']+=1
    v=closure(n)
    if v is None:continue
    forest,roots,c,D,k=v;cnt['primitive_admitted']+=1
    fixtures.append(dict(n=n,c=c,D=D,k=k,roots=roots))
    for root,p in zip(forest,roots):
        for q in (1,2,3,5):
            def mark(t):
                h,w,_,ch=t
                return h,w,(q*w+n//2)//n,[mark(s) for s in ch]
            res,p0=verify_forest([mark(root)],n,q)
            assert p0==p and res%p==0
            cnt['actual_root_resultants']+=1
for c in range(1,300):
    for k in {0,1,c//2,c}:
        l=k+1;B=16*(c+1)
        # exact inequalities used in analytic cutoff proof
        assert B<=2**(3*(c+1))
        assert (1+6*(c+1)**2)<=9*(c+1)**2
        assert 36*c*(c+1)<B*B
        cnt['exact_thresholds']+=1
print(json.dumps({'counts':cnt,'admitted_local_packets':fixtures},sort_keys=True,indent=2))
