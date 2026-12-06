"""Exact regressions for protected-cut product packing and height budget."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod, comb, isqrt
import json
from sympy import factorint, Matrix

cnt=Counter()

def val(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k

@lru_cache(None)
def fac(n):return {int(p):int(k) for p,k in factorint(n).items()}

def subsets(xs):
    xs=tuple(xs)
    for k in range(len(xs)+1):yield from combinations(xs,k)

def abundance(xs):return prod((F(p+1,p) for p in xs),start=F(1))

def budget(beta,M,rows,span):
    """Rows are (H,u) from a common protected modulus; no empty needed."""
    small=sorted((h,u) for h,u in rows if u<M)
    if not small:return
    assert len({h for h,u in small})==len(small)
    z=F(1)
    for (h,u),(k,v) in zip(small,small[1:]):
        assert k>h and gcd(u,beta)==gcd(v,beta)==1
        a=beta**(k-h)*v-u
        assert a>=M and a%M==0
        assert beta**(k-h)*v>M
        z*=F(M,v);cnt['weighted_gap_checks']+=1
    assert z<=beta**span
    cnt['weighted_budget_checks']+=1

# General source-compatible modular data; not actual prime forests.
for beta in (2,5):
    for M in range(3,221):
        if gcd(beta,M)!=1:continue
        g=next((j for j in range(1,M+1) if pow(beta,j,M)==M-1),None)
        if g is None:continue
        assert pow(beta,2*g,M)==1
        for n in (g,3*g,5*g):
            rows=[(h,(-pow(beta,n-h,M))%M) for h in range(n+1)]
            rows=[(h,u) for h,u in rows if gcd(u,beta)==1]
            assert rows[0]==(0,1)
            budget(beta,M,rows,n)
            for K in sorted({1,2,3,isqrt(M),M//4,M//2,M-1}):
                if not 1<=K<M:continue
                selected=[(h,u) for h,u in rows if u<=K]
                assert M**(len(selected)-1)<=beta**n*K**(len(selected)-1)
                U=sorted({u for h,u in selected});assert U[0]==1
                reps={u:(n-h)%g for h,u in selected}
                ps=sorted({p for u in U for p in fac(u)})
                r=int(Matrix([[fac(u).get(p,0) for p in ps] for u in U]).rank()) if ps else 0
                D={1:0}
                for d in range(1,6):
                    if 2*K**d>=M:break
                    D={p*u:(v+reps[u])%g for p,v in D.items() for u in U}
                    assert len(D)>=d*(len(U)-1)+1 and len(D)>=comb(d+r,r)
                    assert M**len(D)<=beta**g*(2*K**d)**len(D)
                    assert len(set(D.values()))==len(D)
                    cyc=sorted((v,p) for p,v in D.items())
                    if len(cyc)>1:
                        for (s,p),(t,q) in zip(cyc,cyc[1:]+[(cyc[0][0]+g,cyc[0][1])]):
                            j=t-s
                            assert (pow(beta,j,M)*p-q)%M==0 or (pow(beta,j,M)*p+q)%M==0
                            assert M<=2*beta**j*K**d
                            cnt['circular_product_gaps']+=1
                    assert len(selected)<=len(U)*(1+n//(2*g))
                    cnt['product_packing_checks']+=1
                    cnt['rank_binomial_checks']+=1
                cnt['modular_threshold_counts']+=1

# Non-source protected moduli: no assumption beta^n=-1, no empty cut.
for beta in (2,5):
    for M in range(2,121):
        if gcd(beta,M)!=1:continue
        for n in (13,29,61):
            rows=[(h,(-pow(beta,n-h,M))%M) for h in range(n+1)]
            rows=[(h,u) for h,u in rows if gcd(u,beta)==1]
            budget(beta,M,rows,n)
            cnt['general_modulus_profiles']+=1

@lru_cache(None)
def tree(p):
    par={};ch={}
    def visit(v,pa):
        if v in par:raise ValueError('duplicate')
        ff=fac(v+1);cs=tuple(q for q in ff if q not in (2,5))
        if any(ff[q]!=1 for q in cs):raise ValueError('child multiplicity')
        par[v]=pa;ch[v]=cs
        for q in cs:visit(q,v)
    visit(p,None);return par,ch

def forest(beta,n):
    Q=beta**n+1;roots=[];par={};ch={}
    for p,k in fac(Q).items():
        if p in (2,5):continue
        if k!=1:raise ValueError('root multiplicity')
        pp,cc=tree(p)
        if set(par)&set(pp):raise ValueError('overlap')
        roots.append(p);par.update(pp);ch.update(cc)
    S=set(par)
    if len(S)>14:raise ValueError('enumeration size')
    if sum(val(p+1,beta) for p in S)>=n or F(Q,beta**n)*abundance(S)>=2:raise ValueError('budget')
    return roots,par,ch

def ideals(root,ch):
    yield frozenset()
    for ss in product(*(tuple(ideals(q,ch)) for q in ch[root])):
        yield frozenset({root}).union(*ss)

def check_source(beta,n,host):
    gamma=7-beta;Q=beta**n+1;roots,par,ch=host;S=set(par)
    c=val(Q,gamma);b={p:val(p+1,beta) for p in S};w={p:val(p+1,gamma) for p in S}
    H=lambda A:sum(b[p] for p in A)
    def residual(A):
        I=S-A;R=prod(p for p in I if par[p] not in I);M=gamma**(c+sum(w[p] for p in A))*R
        h=H(A);u=M-beta**(n-h)
        assert 1<=u<beta**(n-h) and gcd(u,beta)==1
        assert F(M*beta**h,Q)==abundance(A)
        assert gcd(Q,M)==gamma**c*prod(p for p in roots if p not in A)
        return h,u,M
    groups={r:tuple(ideals(r,ch)) for r in roots}
    allcuts=tuple(frozenset().union(*aa) for aa in product(*(groups[r] for r in roots)))
    data={A:residual(A) for A in allcuts};cnt['actual_local_cut_identities']+=len(data)
    unit=[A for A in allcuts if data[A][1]==1]
    for A,B in combinations(unit,2):
        assert A<=B or B<=A;cnt['actual_unit_chain_checks']+=1
    if beta==5:assert unit==[frozenset()]
    paths={};zprod=F(1);dprod=F(1)
    for p in S:
        A=set();q=p
        while q is not None:A.add(q);q=par[q]
        A=frozenset(A);h,u,_=data[A];T={q for q in S if p in _path(q,par)}
        Mz=beta**H(T)*gamma**sum(w[q] for q in T)
        assert Mz==p*abundance(T)
        r=next(q for q in A if par[q] is None);C=Q//r
        ratio=max(F(1),F(beta**(n-h),Mz));assert u<10*ratio
        zprod*=max(F(1),F(C,u));dprod*=max(F(1),F(C,1)/(10*ratio))
        paths[p]=(A,C,u);cnt['actual_vertex_residuals']+=1
    assert dprod<=zprod<=beta**H(S)
    cnt['actual_global_weighted_budgets']+=1
    if roots:
        Cmin=Q//max(roots)
        for K in sorted({1,2,3,isqrt(Cmin),Cmin//2,Cmin-1}):
            if not 1<=K<Cmin:continue
            N=sum(u<=K for A,C,u in paths.values())
            assert Cmin**N<=beta**H(S)*K**N
            cnt['actual_global_count_bounds']+=1
    for rr in subsets(roots):
        if not rr:continue
        S0=set().union(*(set(tree(r)[0]) for r in rr));M=Q//prod(rr)
        if M==1:continue
        cuts=[A for A in allcuts if A<=S0]
        rows=[(data[A][0],data[A][1]) for A in cuts]
        assert all(data[A][2]%M==0 for A in cuts)
        budget(beta,M,rows,H(S0));cnt['actual_protected_groups']+=1
        for A0 in cuts:
            B=tuple(sorted(p for p in S0-A0 if par[p] is None or par[p] in A0))
            if len(B)>8:continue
            star=A0.union(B);us=data[star][1];z=F(1)
            for J in subsets(B):
                A=A0.union(J);h,u,_=data[A]
                assert u<=us*beta**(H(star)-h)
                if A:z*=max(F(1),F(M,us*beta**(H(star)-h)))
            assert z<=beta**H(S0);cnt['actual_toggle_product_budgets']+=1
    return paths,data

def _path(p,par):
    while p is not None:
        yield p;p=par[p]

for beta in (2,5):
    for n in range(1,31):
        try:host=forest(beta,n)
        except ValueError:
            cnt['rejected_local_sources']+=1;continue
        check_source(beta,n,host);cnt['admitted_local_sources']+=1
for a,e in ((2,1),(6,1),(18,4)):
    h2=forest(2,a);h5=forest(5,e);P=set(h2[1])|set(h5[1])
    assert not set(h2[1])&set(h5[1])
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    paths,data=check_source(2,a,h2);check_source(5,e,h5)
    assert sum(u==1 for A,C,u in paths.values())<=13
    for A,(h,u,M) in data.items():
        if A and u==1:
            P2=P-A;v=a-h
            assert (2**v+1)*(5**e+1)*prod(p+1 for p in P2)==2**(v+1)*5**e*prod(P2)
            cnt['actual_unit_reconstructions']+=1
    cnt['known_exact_E_controls']+=1

print(json.dumps({'status':'PASS','scope':'Finite modular arithmetic and locally admissible complete sources n<=30, including 3 known exact E controls outside H2; no proof by finite computation.', 'counts':dict(sorted(cnt.items()))},indent=2))
