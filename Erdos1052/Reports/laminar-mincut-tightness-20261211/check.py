#!/usr/bin/env python3
"""Exact finite regression for laminar cut / feedback carry theorems.
Relaxed networks and polynomials are NOT UPNs. All log-capacity comparisons
are by integer multiplicative products, not floating point.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import prod, factorial
import json
import random

C=Counter()
RNG=random.Random(1052)

KNOWN=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},
       {2:6,3:1,5:1,7:1,13:1},
       {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]

def factor(n):
    a=Counter(); d=2
    while d*d<=n:
        while n%d==0: a[d]+=1; n//=d
        d=3 if d==2 else d+2
    if n>1:a[n]+=1
    return a

def subsets(xs):
    for mask in range(1<<len(xs)):
        yield frozenset(p for i,p in enumerate(xs) if mask>>i&1)

def abund(xs):return prod((F(x+1,x) for x in xs),start=F(1))

def weight(xs):return prod((F(1,p-1) for p in xs),start=F(1))

def band(D):
    assert D>=3
    return (D.bit_length()-1).bit_length()-1

def is_chain(I,cut):
    return all(cut[p]<=cut[q] or cut[q]<=cut[p] for p,q in combinations(I,2))

def graph_check(nodes,W,targets,leaf_rows,actual=False):
    odd=tuple(p for p in nodes if p!=2)
    S=list(subsets(odd))
    nodes=set(nodes)
    def edge(A,B):return prod(q**W.get((p,q),0) for p in A for q in B if q!=2)
    cap={U:edge(nodes-U,U) for U in S}
    absorb={p:F(edge(nodes-{p},{p}),edge({p},nodes-{p})) for p in odd}
    assert all(a>1 for a in absorb.values())
    # Exact rational version of |U| < 1+log_2 D. Synthetic graphs
    # are chosen to have absorption >=1 bit per odd vertex.
    for U in S:
        if U:
            assert cap[U]>=3 and cap[U]%2 and 2**(len(U)-1)<cap[U]
            C['nonempty_cuts']+=1
    pairs=((A,B) for A in S for B in S) if len(S)<=32 else ((RNG.choice(S),RNG.choice(S)) for _ in range(250))
    for A,B in pairs:
        I=A&B; X=A-B; Y=B-A; O=nodes-(A|B)
        assert F(cap[A]*cap[B],cap[I]*cap[A|B])==edge(X,Y)*edge(Y,X)
        ratio=F(cap[A]*cap[B],cap[X]*cap[Y])
        assert ratio==prod((absorb[p] for p in I),start=F(1))*edge(O,I)*edge(I,O)
        if I: assert ratio>1
        C['cut_identities']+=1
    D={}; U={}
    for q in odd:
        D[q]=min(cap[A] for A in S if q in A)
        minima=[A for A in S if q in A and cap[A]==D[q]]
        U[q]=frozenset.intersection(*minima)
        assert cap[U[q]]==D[q] and all(U[q]<=A for A in minima)
        for p in U[q]:assert min(cap[A] for A in S if p in A)<=D[q]
        C['canonical_cuts']+=1
    for p,q in combinations(odd,2):
        assert U[p].isdisjoint(U[q]) or U[p]<=U[q] or U[q]<=U[p]
        if p in U[q]: assert U[p]<=U[q] and D[p]<=D[q]
        if q in U[p]: assert U[q]<=U[p] and D[q]<=D[p]
        if U[p]<U[q] or U[q]<U[p]:C['strict_nested_pairs']+=1
        if U[p]==U[q]:C['equal_cut_pairs']+=1
        C['laminar_pairs']+=1
    # Independently enumerate maximal distinct cuts below bit thresholds.
    for L in (2,3,4,8,16,32,64):
        qs=[p for p in odd if D[p]<=2**L]
        eligible=set(U[p] for p in qs)
        maxima=[A for A in eligible if not any(A<B for B in eligible)]
        assert all(A.isdisjoint(B) for A,B in combinations(maxima,2))
        assert set(qs)<=set().union(*maxima)
        witness=[]
        for A in maxima:
            r=min(factor(cap[A])) if cap[A]<10**8 else next(p for p in A if cap[A]%p==0)
            assert r in A and r<=2**L
            witness.append(r)
        assert len(witness)==len(set(witness)) and len(maxima)<=2**L
        assert len(qs)<=(L+1)*2**L
        tail=weight([])*sum((F(1,p-1) for p in qs if p>2**(2*L)),F(0))
        assert tail<=F(2*(L+1),2**L)
        C['small_cut_count_controls']+=1
    T=max(map(band,D.values()),default=0)
    cum=[]; mass=[]
    for t in range(T+1):
        mass.append(sum((F(1,p-1) for p in odd if band(D[p])==t),F(0)))
        cum.append(sum(mass,F(0)))
        # Crude analytic cumulative harmonic bound, with an exact test here.
        assert cum[-1]<=32*(t+1)
        C['harmonic_band_controls']+=1
    # Abel identity and convergence envelope for exponent 2.
    assert sum((mass[t]/(t+1)**2 for t in range(T+1)),F(0))==sum((cum[t]*(F(1,(t+1)**2)-F(1,(t+2)**2)) for t in range(T)),F(0))+cum[T]/(T+1)**2
    C['abel_controls']+=1
    for j in range(2,min(5,len(targets))+1):
        cmp_mass=F(0); noncomp=F(0)
        for I in combinations(targets,j):
            if is_chain(I,U):
                p=min(I,key=lambda q:(len(U[q]),q))
                assert all(U[p]<=U[q] for q in I)
                cmp_mass+=weight(I)
                C['comparable_tuple_controls']+=1
            else:
                p,q=next((p,q) for p,q in combinations(I,2) if U[p].isdisjoint(U[q]))
                # leaf_rows may be relaxed in synthetic graphs. In either case
                # each reported incidence consumes an actual unit of W.
                counted=[s for s,Q in leaf_rows if set(I)<=Q]
                external_p=sum(W.get((s,p),0) for s in nodes-U[p])
                external_q=sum(W.get((s,q),0) for s in nodes-U[q])
                assert all(s not in U[p] or s not in U[q] for s in counted)
                assert len(counted)<=external_p+external_q
                assert D[p]%p**external_p==0 and D[q]%q**external_q==0
                C['disjoint_cut_tuple_controls']+=1
        bound=F(0)
        for p in targets:
            anc=sum((F(1,q-1) for q in targets if q!=p and U[p]<=U[q]),F(0))
            bound+=F(1,p-1)*anc**(j-1)/factorial(j-1)
        assert cmp_mass<=bound
        C['comparable_weight_controls']+=1
    if actual:C['actual_graphs']+=1
    else:C['synthetic_graphs']+=1
    return U,D


def pmul(a,b):
    c=Counter()
    for i,x in a.items():
        for j,y in b.items():c[i+j]+=x*y
    return {i:x for i,x in c.items() if x}

def pscale(a,c,w=0):return {i+w:c*x for i,x in a.items() if c*x}

def minusone(a):
    a=dict(a);a[0]=a.get(0,0)-1
    return {i:x for i,x in a.items() if x}

def evalp(a,p):return sum(c*p**i for i,c in a.items())

def norm(a):return sum(abs(c) for c in a.values())

def carries(P,p,e):
    assert evalp(P,p)==p**e+1 and max(P)<e and P[0]%2==0
    R=minusone(P);R[e]=-1
    ds=sorted(R);assert ds[0]==0 and ds[-1]==e
    prefix=0;zs=[];gaps=[]
    for i,j in zip(ds,ds[1:]):
        prefix+=R[i]*p**i;assert prefix%p**j==0
        z=prefix//p**j;assert z and z%2
        zs.append(z);gaps.append(j-i);C['nonzero_carries']+=1
    assert zs[-1]==1 and sum(gaps)==e
    assert norm(R)>=2+sum((p**g-1)*abs(z) for g,z in zip(gaps,zs))
    assert sum(p**g-1 for g in gaps)<=norm(P)
    C['carry_norm_controls']+=1
    return len(gaps)


def feedback_check(es,W,fs,x,U,D):
    nodes=set(es);odd=nodes-{2}
    suppliers={p:[q for q in nodes if W.get((q,p),0)] for p in odd}
    split={p for p in odd if len(suppliers[p])>=2}
    extra=sorted(odd-split)[:3]
    profiles=[{2}|split|set(E) for E in subsets(extra)]
    if 5 in nodes and all(p in (2,5) or es[p]==1 for p in nodes):profiles.append({2,5})
    for hubs in profiles:
        parent={p:suppliers[p][0] for p in odd-hubs}
        assert all(len(suppliers[p])==1 for p in parent)
        def hub(p):
            while p not in hubs:p=parent[p]
            return p
        for p in hubs-{2}:
            B={q for q in nodes if hub(q)==p}
            d=es[p]-sum(W.get((q,p),0) for q in B);assert d>=1
            charged={q for q in B-{p} if W.get((q,p),0)}
            core={p}
            for q in charged:
                while q!=p:core.add(q);q=parent[q]
            Fcore=abund(x[q] for q in core);Cf=Fcore.numerator
            assert Fcore.denominator==p**d and Cf<2*p**d
            boundary=[q for q in B-core if parent[q] in core]
            assert Cf%prod(x[q] for q in boundary)==0
            assert all(x[q]<2*p**d for q in B-core)
            C['feedback_core_controls']+=1
            coeff={};poly={}
            for q in sorted(core-{p},key=lambda q:x[q]):
                kids=[r for r in core-{p} if parent[r]==q]
                a=(x[q]+1)//(p**W.get((q,p),0)*prod(x[r] for r in kids))
                assert a>=2 and a%2==0
                coeff[q]=a; f={0:1}
                for r in kids:f=pmul(f,poly[r])
                poly[q]=minusone(pscale(f,a,W.get((q,p),0)))
                assert evalp(poly[q],p)==x[q]
            roots=[r for r in core-{p} if parent[r]==p]
            a0=(x[p]+1)//prod(x[r] for r in roots)
            assert a0%2==0 and a0*prod(coeff.values())==Cf
            P={0:a0}
            for r in roots:P=pmul(P,poly[r])
            assert max(P)==es[p]-d and all(a%2==0 for a in P.values())
            assert F(norm(P))<=Cf*F(3,2)**(len(core)-1)
            gaps=carries(P,p,es[p]);C['actual_feedback_polynomials']+=1
            # Exact ancestor-order ideal enumeration.
            anc={}
            for q in charged:
                A=set();r=parent[q]
                while r!=p:
                    if r in charged:A.add(r)
                    r=parent[r]
                anc[q]=A
            ideals=[J for J in subsets(sorted(charged)) if all(anc[q]<=J for q in J)]
            I=len(ideals);M=len(charged)
            assert set(P)<={sum(W.get((q,p),0) for q in J) for J in ideals}
            assert gaps<=len(P)<=I
            assert p**es[p]*I**I<=(I+norm(P))**I
            assert es[p]<=(2*d+2)*I
            if M:
                w=max(len(J) for J in subsets(sorted(charged)) if all(not(anc[q]&J) for q in J))
                assert I*w**w<=(w+M)**w
                C['ideal_width_controls']+=1
            if hubs=={2,5} and p==5:
                assert core==U[5]
                for q in core-{5}:
                    if q>5**d:assert U[q]==U[5] and D[q]==5**d
                C['single_five_feedback_cuts']+=1


def known_checks():
    for es in KNOWN:
        nodes=sorted(es);x={p:p**e for p,e in es.items()};fs={p:factor(y+1) for p,y in x.items()}
        assert prod(y+1 for y in x.values())==2*prod(x.values())
        W={(p,q):k for p,f in fs.items() for q,k in f.items() if q!=2}
        for q in nodes:
            assert sum(fs[p][q] for p in nodes)==es[q]+(q==2)
        split={q for q in nodes if q!=2 and sum(q in fs[p] for p in nodes)>=2}
        unsplit=set(nodes)-{2}-split
        rows=[(p,{q for q in split if fs[p][q]==1}) for p in unsplit if es[p]==1 and not unsplit.intersection(fs[p])]
        U,D=graph_check(nodes,W,sorted(split),rows,True)
        feedback_check(es,W,fs,x,U,D)
        C['known_UPN']+=1


def synthetic_graph_checks():
    ps=[3,5,7,11,13,17,19,23,29,31]
    # A deliberately nested, dissipative two-target instance: 2->3,
    # 2->5, 3->5, 5->3. This is NOT an actual valuation balance.
    W={(2,3):2,(2,5):2,(3,5):1,(5,3):1}
    graph_check([2,3,5],W,[3,5],[],False)
    for _ in range(120):
        n=RNG.randrange(4,9);odd=ps[:n];nodes=[2]+odd
        W={}
        for p in odd:
            for q in odd:
                if p!=q and RNG.randrange(4)==0:W[p,q]=RNG.randrange(1,4)
        for q in odd:
            incoming=prod(q**W.get((p,q),0) for p in odd)
            outgoing=prod(p**W.get((q,p),0) for p in odd)
            # Ensure one bit of positive absorption at each vertex.
            k=0
            while incoming<2*outgoing:incoming*=q;k+=1
            if k:W[2,q]=k
        rows=[(s,{q for q in odd if W.get((s,q),0)==1}) for s in odd]
        graph_check(nodes,W,odd,rows)


def carry_controls():
    for _ in range(400):
        p=RNG.choice([3,5,7,11,13]);s=RNG.randrange(1,8)
        gaps=[RNG.randrange(1,7) for _ in range(s)]
        zs=[RNG.choice([-7,-5,-3,-1,1,3,5,7]) for _ in range(s-1)]+[1]
        pos=0;R={0:p**gaps[0]*zs[0]}
        for i in range(1,s):
            pos+=gaps[i-1];R[pos]=p**gaps[i]*zs[i]-zs[i-1]
        pos+=gaps[-1];R[pos]=-1
        # Delete possible zero coefficients; prefix parity remains valid.
        P={k:v for k,v in R.items() if k<pos and v}
        P[0]+=1
        # Cases with constant cancellation are irrelevant to the source
        # polynomial, which has nonzero even constant; skip them.
        if not P[0]:continue
        assert all(v%2==0 for v in P.values())
        carries(P,p,pos);C['relaxed_carry_polynomials']+=1

if __name__=='__main__':
    known_checks();synthetic_graph_checks();carry_controls()
    print(json.dumps(C,sort_keys=True))
    print('PASS: exact regressions only; synthetic graphs are not unitary perfect numbers.')
