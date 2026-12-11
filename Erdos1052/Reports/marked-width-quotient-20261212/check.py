#!/usr/bin/env python3
"""Finite exact regression checks, not a proof of the universal theorems."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random
import sympy as sp

C=Counter()
rng=Random(105220261212)

def require(x):
    if not x: raise AssertionError

def add(A,B):
    R=dict(A)
    for k,v in B.items(): R[k]=R.get(k,0)+v
    return {k:v for k,v in R.items() if v}
def mul(A,B):
    R={}
    for j,a in A.items():
        for k,b in B.items(): R[j+k]=R.get(j+k,0)+a*b
    return {k:v for k,v in R.items() if v}
def value(A,x): return sum(v*x**k for k,v in A.items())
def norm(A): return sum(map(abs,A.values()))

def paths_and_ideals(parent, w, T):
    N=len(parent); children=[[] for _ in parent]; roots=[]
    for j,p in enumerate(parent):
        (roots if p<0 else children[p]).append(j)
    mark={j for j in range(N) if w[j]>=T}
    has=[False]*N
    for j in reversed(range(N)): has[j]=(j in mark or any(has[i] for i in children[j]))
    chosen={j:next((i for i in children[j] if has[i]), children[j][0]) for j in range(N) if children[j]}
    paths=[]
    for j in range(N):
        if j in chosen.values(): continue
        a=[j]
        while a[-1] in chosen: a.append(chosen[a[-1]])
        paths.append(a)
    active=[a for a in paths if any(i in mark for i in a)]
    deepest={j for j in mark if not any(has[i] for i in children[j])}
    require(len(active)==len(deepest))
    require(sorted(sum(paths,[]))==list(range(N)))
    ideals=[]
    for bits in range(1<<N):
        I={j for j in range(N) if bits>>j&1}
        if all(parent[j]<0 or parent[j] in I for j in I): ideals.append(I)
    projections={tuple(sorted(I&mark)) for I in ideals}
    cap=prod(1+sum(i in mark for i in a) for a in active)
    require(len(projections)<=cap)
    # Independent exhaustive width check on marked vertices.
    anc=[]
    for j in range(N):
        s=set(); p=parent[j]
        while p>=0: s.add(p); p=parent[p]
        anc.append(s)
    M=sorted(mark); width=0
    for bits in range(1<<len(M)):
        U=[M[j] for j in range(len(M)) if bits>>j&1]
        if all(i not in anc[j] and j not in anc[i] for x,i in enumerate(U) for j in U[x+1:]): width=max(width,len(U))
    require(width==len(active))
    return children,roots,mark,active,paths,ideals,cap

def poly_forest(parent,h,w,T,beta=5,foreign=None,direct=1):
    children,roots,mark,active,paths,ideals,cap=paths_and_ideals(parent,w,T)
    if foreign is None: foreign=[2**z for z in h]
    Ps=[None]*len(parent)
    for j in reversed(range(len(parent))):
        P={w[j] if j in mark else 0: foreign[j]*(1 if j in mark else beta**w[j])}
        for i in children[j]: P=mul(P,Ps[i])
        Ps[j]=add(P,{0:-1})
    P={0:direct}
    for j in roots: P=mul(P,Ps[j])
    H=sum(h); low=sum(z for j,z in enumerate(w) if j not in mark)
    require(all(v%2==(k==0) for k,v in P.items()))
    require(0 in P and len(P)<=cap)
    F=direct*prod(foreign)
    require(norm(P)<=2**len(parent)*F*beta**low<=F**2*beta**low)
    C['polynomial_forest_controls']+=1
    C['ancestor_ideals_checked']+=len(ideals)
    return P,active,paths,ideals,cap,low

def rounded_width(parent,h,w,T,m,Q):
    P,active,paths,ideals,cap,low=poly_forest(parent,h,w,T)
    prefixes=[]; states=set()
    for path in paths:
        S=[0]
        for j in path: S.append(S[-1]+(w[j] if w[j]>=T else 0))
        prefixes.append(S); states.update(s%m for s in S if s%m)
    k=len(states); q=None
    # Direct deterministic search for a denominator; pigeonhole supplies existence.
    for a in range(1,min(m,Q**k)+1):
        if all(Q*min(a*s%m,m-a*s%m)<m for s in states): q=a;break
    require(q is not None and q<=Q**k)
    j=[0]*len(w)
    for path,S in zip(paths,prefixes):
        U=[(2*q*s+m)//(2*m) for s in S]
        require(all(Q*abs(q*s-m*u)<m or q*s==m*u for s,u in zip(S,U)))
        for r,v in enumerate(path):j[v]=U[r+1]-U[r];require(j[v]>=0 and (w[v]>=T or j[v]==0))
    D=[sum(q*w[v]-m*j[v] for v in I) for I in ideals]
    require(Q*(max(D)-min(D)-q*low)<=2*len(active)*m)
    C['phase_rounding_controls']+=1; C['phase_ideal_controls']+=len(D)
    return q,j,D

def quotient_gaps(P,beta,m,ell,cap,Budget):
    require(value(P,beta)*(beta**ell+1)==beta**m+1)
    G=add(mul(P,{0:1,ell:1}),{0:-1})
    require(value(G,beta)==beta**m)
    require({k for k,v in G.items() if v%2}=={ell})
    require(max(G)<m)
    require(norm(G)<beta**Budget)
    S=sorted(k for k in G if k>=ell)
    require(S[0]==ell and len(S)<=2*cap)
    for a,b in zip(S,S[1:]+[m]):
        x=value({k:v for k,v in G.items() if k<=a},beta)
        require(x%2==1 and x%beta**b==0 and 0<abs(x)<=norm(G)*beta**a)
        require(b-a<Budget)
        C['protected_gaps']+=1
    require(m-ell<2*cap*Budget)
    C['quotient_gap_controls']+=1

def factor(n): return {int(p):int(k) for p,k in sp.factorint(n).items()}
def closure(Q,S=(2,5)):
    fac=factor(Q); direct=prod(p**e for p,e in fac.items() if p in S)
    parent=[]; h=[]; w=[]; labels=[]; foreign=[]; seen=set()
    def visit(p,par):
        if p in seen: return False
        seen.add(p); j=len(parent); parent.append(par); labels.append(p)
        f=factor(p+1); h.append(f.get(2,0)); w.append(f.get(5,0)); foreign.append(prod(r**e for r,e in f.items() if r in S and r!=5))
        for r,e in f.items():
            if r in S: continue
            if e!=1 or not visit(r,j): return False
        return True
    for p,e in fac.items():
        if p in S:continue
        if e!=1 or not visit(p,-1):return None
    return parent,h,w,labels,foreign,direct

def resultant_checks(parent,h,w,labels,m):
    children=[[] for _ in parent]
    for j,p in enumerate(parent):
        if p>=0:children[p].append(j)
    roots=[j for j,p in enumerate(parent) if p<0]
    Z=sp.Symbol('Z')
    for r in roots:
        nodes=[]
        def descend(i):
            nodes.append(i)
            for j in children[i]:descend(j)
        descend(r)
        ix={v:i for i,v in enumerate(nodes)}
        pa=[-1 if j==r else ix[parent[j]] for j in nodes]; hh=[h[j] for j in nodes]; ww=[w[j] for j in nodes]
        if len(nodes)>11:continue
        for T,Q in [(1,3),(2,4),(3,5)]:
            q,j,D=rounded_width(pa,hh,ww,T,m,Q)
            if q>20:continue
            R=[None]*len(nodes); J=[0]*len(nodes)
            for a,v in reversed(list(enumerate(nodes))):
                kids=[ix[x] for x in children[v]]
                J[a]=j[a]+sum(J[i] for i in kids)
                R[a]=add(mul({0:2**hh[a]*5**ww[a]}, product_polys([R[i] for i in kids])),{J[a]:-1})
            require(value(R[0],1)==labels[r])
            # Independent exact multiplication determinant modulo Z^q+5^m.
            M=[[0]*q for _ in range(q)]
            for col in range(q):
                for exp,coef in R[0].items():
                    v,colrow=divmod(col+exp,q)
                    M[colrow][col]+=coef*(-5**m)**v
            det=abs(int(sp.Matrix(M).det(method='bareiss')))
            require(det%2==1 and det%labels[r]==0)
            forced=m*J[0]+min(D)
            require(forced>=0 and det%5**forced==0)
            require(det<=2**(q*(sum(hh)+len(hh)))*5**(m*J[0]+max(D)))
            require(labels[r]<=5**(max(D)-min(D))*2**(q*(sum(hh)+len(hh))))
            C['actual_root_resultants']+=1

def product_polys(Ps):
    R={0:1}
    for P in Ps:R=mul(R,P)
    return R

def run():
    for _ in range(160):
        N=rng.randrange(1,9); parent=[-1]+[rng.randrange(-1,j) for j in range(1,N)]
        h=[rng.randrange(1,4) for _ in parent]; w=[rng.randrange(0,8) for _ in parent]; T=rng.randrange(1,6);m=rng.randrange(4,30);Q=rng.randrange(3,8)
        rounded_width(parent,h,w,T,m,Q)
    for beta in [3,5,7,11]:
        for ell in range(1,6):
            for t in (3,5,7):
                m=ell*t; A=(beta**m+1)//(beta**ell+1)
                for _ in range(4):
                    P={0:A}
                    for i in range(3):
                        k=rng.randrange(0,m-ell-1); v=2*rng.randrange(-6,7)
                        P=add(P,{k:beta*v,k+1:-v})
                    G=add(mul(P,{0:1,ell:1}),{0:-1});budget=1
                    while beta**budget<=norm(G):budget+=1
                    quotient_gaps(P,beta,m,ell,len(P),budget)
                    C['synthetic_quotients']+=1
    for m in range(3,19):
        for ell in range(1,m):
            if m%ell or m//ell%2==0:continue
            A=(5**m+1)//(5**ell+1); C['local_quotient_candidates']+=1
            out=closure(A)
            if out is None:continue
            pa,h,w,labels,foreign,direct=out
            F=prod(Fraction(p+1,p) for p in labels)
            if F>=2 or not labels:continue
            require(direct==1 and value({0:A},5)==prod(labels[j] for j,p in enumerate(pa) if p<0))
            require(F*A==2**sum(h)*5**sum(w) and sum(w)<m-ell)
            C['locally_admissible_quotients']+=1
            for T in (1,2,3,5):
                P,act,paths,ideals,cap,low=poly_forest(pa,h,w,T)
                quotient_gaps(P,5,m,ell,cap,sum(h)+low+1)
            resultant_checks(pa,h,w,labels,m)
    for n in (6,60,90,87360,146361946186458562560000):
        f=factor(n);require(prod(p**e+1 for p,e in f.items())==2*n);C['known_UPN_balance']+=1
        # Check actual beta=5 full-source forest when present.
        e=f.get(5,0)
        if not e or any(k!=1 for p,k in f.items() if p not in (2,5)):continue
        out=closure(5**e+1)
        if out is None:continue
        pa,h,w,labels,foreign,direct=out
        require(set(labels)<=set(f) and prod(Fraction(p+1,p) for p in labels)*(5**e+1)==2**(sum(h)+1)*5**sum(w))
        C['known_UPN_five_forests']+=1
        resultant_checks(pa,h,w,labels,e)
    print(dict(sorted(C.items())))
    print('PASS: exact finite controls; synthetic/local quotient examples are not additional UPNs or H2 solutions.')
if __name__=='__main__':run()
