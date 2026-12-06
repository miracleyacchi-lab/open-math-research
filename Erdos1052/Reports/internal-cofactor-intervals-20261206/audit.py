"""Exact regressions for internal protected-cut budgets and residual-ratio packing.
Arithmetic fixtures are not unitary-perfect numbers. Local forests are not H2 solutions.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, isqrt, prod
import json
import sympy as sp

cnt = Counter()

def val(x, p):
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k

@lru_cache(None)
def factor(x):
    return {int(p): int(e) for p,e in sp.factorint(x).items()}

def abundance(S):
    return prod((F(p+1,p) for p in S), start=F(1))

def subsets(xs):
    xs = tuple(xs)
    for k in range(len(xs)+1):
        yield from combinations(xs,k)

def flog(x,b):
    assert x>=1
    k=0
    while x>=b:
        x//=b
        k+=1
    return k

def clog(x,b):
    k=flog(x,b)
    return k+(b**k<x)

def affrank(U):
    if len(U)<=1:return 0
    fs=[factor(u) for u in U]
    ps=sorted(set().union(*(set(f) for f in fs)))
    rows=[[F(f.get(p,0)-fs[0].get(p,0)) for p in ps] for f in fs[1:]]
    rank=0
    for j in range(len(ps)):
        k=next((i for i in range(rank,len(rows)) if rows[i][j]),None)
        if k is None:continue
        rows[rank],rows[k]=rows[k],rows[rank]
        z=rows[rank][j];rows[rank]=[x/z for x in rows[rank]]
        for i in range(rank+1,len(rows)):
            z=rows[i][j]
            if z:rows[i]=[a-z*b for a,b in zip(rows[i],rows[rank])]
        rank+=1
        if rank==len(rows):break
    return rank

def packing(beta,M,rows,K):
    """Every row (height,residual) has the same beta^height*residual modulo M."""
    if M<=K:return
    rows=[(h,u) for h,u in rows if u<=K]
    if not rows:return
    hspan=max(h for h,u in rows)-min(h for h,u in rows)
    reps={u:h for h,u in rows}
    U=sorted(reps);r=affrank(U)
    for h,u in rows:
        assert 1<=u<=K and gcd(u,beta)==gcd(u,M)==1
        assert (pow(beta,h,M)*u-pow(beta,rows[0][0],M)*rows[0][1])%M==0
    D={1:0}
    if K==1:ds=[1]
    else:
        ds=list(range(1,7))
    for d in ds:
        if K**d>=M:break
        # Pad products to the SAME number d of factors; no assumption that 1 is in U.
        D={p*u:t+reps[u] for p,t in D.items() for u in U}
        assert len(D)>=d*(len(U)-1)+1
        assert len(D)>=comb(d+r,r)
        ss=sorted((t,p) for p,t in D.items())
        assert len(set(t for t,p in ss))==len(D)
        for (t,p),(s,q) in zip(ss,ss[1:]):
            j=s-t
            z=beta**j*q-p
            assert z and z%M==0
            assert M<beta**j*K**d
            cnt['linear_product_gaps']+=1
        N=len(D)-1
        # N*log_beta(M/K^d)<=d*hspan, exact integer cross multiplication.
        assert M**N<=beta**(d*hspan)*K**(d*N)
        cnt['linear_product_packing']+=1
        cnt['affine_rank_binomial']+=1
    if K>1 and M>=K*K and flog(M,beta)**2>=8*hspan*clog(K,beta):
        assert r<=1
        cnt['sufficient_rank_one_checks']+=1
        if r==1:cnt['nontrivial_rank_one_checks']+=1

# General modulus arithmetic (most M do not divide beta^n+1).
for beta in (2,5):
    for M in range(3,181):
        if gcd(M,beta)!=1:continue
        for n in (17,31,63):
            rows=[(h,(-pow(beta,n-h,M))%M) for h in range(n)]
            rows=[(h,u) for h,u in rows if u and gcd(u,beta)==1]
            for K in sorted({1,2,3,isqrt(M),M//4,M//2,M-1}):
                if 1<=K<M:
                    packing(beta,M,rows,K)
                    cnt['modular_threshold_profiles']+=1
            cnt['modular_profiles']+=1
            if (pow(beta,n,M)+1)%M:cnt['non_source_modulus_profiles']+=1

# Purpose-built nontrivial rank-one modular examples with large modulus.
# M=beta^h*u1-u0 gives the required two residuals with identical scaled congruence.
for beta in (2,5):
    for h in (4,12,30,80,120):
        for u0,u1 in ((3,7),(7,11),(9,49),(11,13),(13,17),(19,23)):
            if gcd(beta,u0*u1)>1:continue
            M=beta**h*u1-u0
            assert gcd(M,beta)==gcd(M,u0)==gcd(M,u1)==1
            # Use arbitrary h span and shared residue, not a fabricated source forest.
            packing(beta,M,[(0,u0),(h,u1)],max(u0,u1))
            cnt['constructed_ratio_profiles']+=1

# Affine rank-one integer geometry. Disjoint prime support endpoints; interior
# points cannot be coprime to ANY point on the line segment.
for A,B in ((2,3),(3,5),(4,7),(7,11),(6,35),(15,49)):
    assert gcd(A,B)==1
    for d in range(1,13):
        U=[A**(d-i)*B**i for i in range(d+1)]
        assert affrank(U)==1
        for i,j in combinations(range(d+1),2):
            assert (gcd(U[i],U[j])==1)==(i==0 and j==d)
            cnt['rank_one_geometry_pairs']+=1

@lru_cache(None)
def tree(root):
    par={};ch={}
    def visit(p,pa):
        if p in par:raise ValueError('duplicate')
        ff=factor(p+1);cs=tuple(sorted(q for q in ff if q not in (2,5)))
        if any(ff[q]!=1 for q in cs):raise ValueError('repeat child')
        par[p]=pa;ch[p]=cs
        for q in cs:visit(q,p)
    visit(root,None)
    return par,ch

def forest(beta,n):
    Q=beta**n+1;roots=[];par={};ch={}
    for p,k in factor(Q).items():
        if p in (2,5):continue
        if k!=1:raise ValueError('repeat root')
        pp,cc=tree(p)
        if set(par)&set(pp):raise ValueError('overlap')
        roots.append(p);par.update(pp);ch.update(cc)
    S=set(par)
    if len(S)>14:raise ValueError('enumeration size')
    if sum(val(p+1,beta) for p in S)>=n or F(Q,beta**n)*abundance(S)>=2:
        raise ValueError('budget')
    return tuple(roots),par,ch

def ancestors(p,par):
    out=[]
    while p is not None:
        out.append(p);p=par[p]
    return out[::-1]

def ideals(p,ch):
    yield frozenset()
    for ss in product(*(tuple(ideals(q,ch)) for q in ch[p])):
        yield frozenset({p}).union(*ss)

def interval_budget(beta,M,A0,cuts,data):
    if M<=1:return
    H0,u0,_=data[A0]
    selected=sorted((data[A][0],data[A][1]) for A in cuts if A!=A0 and data[A][1]<M)
    assert all(data[A][2]%M==0 for A in cuts)
    z=F(1);hprev=H0;uprev=u0
    for h,u in selected:
        assert h>hprev
        if uprev<M:
            diff=beta**(h-hprev)*u-uprev
            assert diff>=M and diff%M==0
        else:
            assert beta**(h-hprev)*u>uprev>=M
        assert beta**(h-hprev)*u>M
        z*=F(M,u);hprev=h;uprev=u
        cnt['local_weighted_gaps']+=1
    span=max(data[A][0] for A in cuts)-H0
    assert z<=beta**span
    cnt['local_interval_budgets']+=1
    if u0>=M:cnt['large_baseline_budgets']+=1
    if u0>=M and selected:cnt['large_baseline_nonempty']+=1
    if selected:cnt['nonempty_low_interval_budgets']+=1


def check_source(beta,n,host):
    Q=beta**n+1;gamma=7-beta;roots,par,ch=host;S=set(par)
    b={p:val(p+1,beta) for p in S};c={p:val(p+1,gamma) for p in S}
    cross0=val(Q,gamma)
    H=lambda A:sum(b[p] for p in A)
    W=lambda A:sum(c[p] for p in A)
    mass=lambda A:beta**H(A)*gamma**W(A)
    rootprod=lambda A:prod(p for p in A if par[p] not in A)
    paths={p:ancestors(p,par) for p in S}
    sub={p:{q for q in S if p in paths[q]} for p in S}
    allcuts=tuple(frozenset().union(*aa) for aa in product(*(tuple(ideals(r,ch)) for r in roots)))
    data={}
    for A in allcuts:
        M=gamma**(cross0+W(A))*rootprod(S-A);h=H(A);u=M-beta**(n-h)
        assert 1<=u<beta**(n-h) and gcd(u,beta)==1
        assert F(M*beta**h,Q)==abundance(A)
        data[A]=(h,u,M);cnt['local_cut_identities']+=1
    assert len({(h,u) for h,u,M in data.values()})==len(data)
    D={};U={};delta={}
    for p in S:
        A0=frozenset(paths[p][:-1]);Az=frozenset(paths[p]);h0,u0,m0=data[A0]
        h,u,m=data[Az];D[p]=m0//p;U[p]=u
        assert D[p]*p==m0 and D[p]*p==beta**(n-h0)+u0
        assert 1<=u0<=D[p] and gcd(u0,D[p])==1
        assert beta**b[p]*u==D[p]+u0
        Mz=mass(sub[p]);assert Mz==p*abundance(sub[p])
        delta[p]=max(F(1),F(beta**(n-h),Mz))
        assert u<10*delta[p]
        for q in ch[p]:
            qD=data[frozenset(paths[q][:-1])][2]//q
            assert qD==D[p]*gamma**c[p]*prod(x for x in ch[p] if x!=q)
        cuts=[A0|B for B in ideals(p,ch)]
        interval_budget(beta,D[p],A0,cuts,data)
        for K in sorted({1,2,3,isqrt(D[p]),D[p]//2,D[p]-1}):
            if K>=1:packing(beta,D[p],[(data[A][0]-h0,data[A][1]) for A in cuts],K)
        for A in cuts:
            for q in sub[p]-A:
                if par[q] in A:
                    B=A|{q};assert gcd(data[A][1],data[B][1])==1
                    cnt['actual_adjacent_coprime']+=1
        cnt['internal_vertex_identities']+=1
    # General intervals, using the maximal common protecting factor. This includes
    # arbitrary base cuts, arbitrary end cuts, and large starting residuals.
    for A0 in allcuts:
        for A1 in allcuts:
            if not A0<A1:continue
            cuts=[A for A in allcuts if A0<=A<=A1]
            M=0
            for A in cuts:M=gcd(M,data[A][2])
            interval_budget(beta,M,A0,cuts,data)
            cnt['actual_nested_intervals']+=1
    for T in sorted({1,2,3,5,10,30}|set(D.values())|{max(1,d-1) for d in D.values()}):
        low={p for p in S if D[p]<=T};high=S-low
        assert all(set(paths[p])<=low for p in low)
        first=[p for p in high if par[p] not in high]
        assert set().union(*(sub[p] for p in first))==high
        assert sum(len(sub[p]) for p in first)==len(high)
        if low:
            v=max(low,key=lambda p:(len(paths[p]),p));J=set(paths[v]);O=S-(J|sub[v])
            # Off-path earlier side trees contain every remaining low vertex.
            assert low-J<=O
            assert D[v]%rootprod(O)==0
            assert mass(low-J)<=mass(O)<2*T if O else mass(low-J)==1
            if beta==5:assert 2**len(low)<=2*T*T
            elif T>=3:assert len(low)<=3*T*T+3*T.bit_length()+3
            cnt['low_cofactor_path_controls']+=1
            if len(low-J):cnt['nontrivial_off_path_controls']+=1
        z=prod((max(F(1),F(T,U[p])) for p in high),start=F(1))
        assert z<=beta**H(high)
        z2=prod((max(F(1),F(T,1)/(10*delta[p])) for p in high),start=F(1))
        assert z2<=z
        for K in sorted({1,2,3,isqrt(T),T//2,T-1}):
            if not 1<=K<T:continue
            N=sum(U[p]<=K for p in high)
            assert T**N<=beta**H(high)*K**N
            cnt['threshold_count_controls']+=1
            if N:cnt['nonempty_high_low_residual_controls']+=1
            if beta==2 and T>=3:
                Lb=3*T*T+3*T.bit_length()+3
                r=max(0,sum(U[p]<=K for p in S)-Lb)
                assert T**r<=beta**H(S)*K**r
                cnt['binary_global_count_controls']+=1
        cnt['threshold_budgets']+=1
    # Exact integer version of the optimized five-source inequality, using
    # ceil(log2 K) and log2 5<7/3, with a safely rounded square-root bound.
    if beta==5:
        Hs=H(S)
        for K in sorted({1,2,3,5,10}|set(U.values())):
            N=sum(u<=K for u in U.values())
            excess=max(0,N-2*clog(K,2)-1)
            assert 3*excess**2<=56*Hs
            cnt['five_optimized_coarse_count_controls']+=1
    return S

# Full source closures, not general E unless explicitly checked below.
for beta in (2,5):
    for n in range(1,37):
        try:host=forest(beta,n)
        except ValueError:
            cnt['rejected_local_sources']+=1;continue
        check_source(beta,n,host)
        cnt['admitted_local_sources']+=1
for a,e in ((2,1),(6,1),(18,4)):
    s2=check_source(2,a,forest(2,a));s5=check_source(5,e,forest(5,e));P=s2|s5
    assert not s2&s5
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    cnt['known_E_controls_outside_H2']+=1

for key in ('large_baseline_nonempty','nonempty_high_low_residual_controls','nontrivial_off_path_controls','nontrivial_rank_one_checks'):
    cnt[key]+=0
print(json.dumps({'status':'PASS','scope':'Exact integer/Fraction local-forest and modular arithmetic regressions; three known E balances outside H2. Not a universal proof or H2 solution.', 'counts':dict(sorted(cnt.items()))},indent=2))
