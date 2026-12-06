from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod
import json
import sympy as sp

@lru_cache(None)
def factor(n): return {int(p):int(k) for p,k in sp.factorint(n).items()}
def val(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
def abundance(S): return prod((F(p+1,p) for p in S),start=F(1))
@lru_cache(None)
def tree(p):
    par={};ch={}
    def visit(v,parent):
        if v in par:raise ValueError('repeated vertex')
        par[v]=parent;ff=factor(v+1);cc=tuple(sorted(q for q in ff if q not in (2,5)))
        if any(ff[q]!=1 for q in cc):raise ValueError('repeated child')
        ch[v]=cc
        for q in cc:visit(q,v)
    visit(p,None)
    return par,ch
def subsets(xs):
    for k in range(len(xs)+1):yield from combinations(xs,k)
def levels(M,beta,d):
    L=0
    while M*beta**L<beta**d:L+=1
    return L
counts=Counter()

def check(beta,n,d,Q,roots,kind,transfer=None):
    gamma=7-beta;par={};ch={}
    for p in roots:
        pp,cc=tree(p)
        if set(pp)&set(par):return
        par.update(pp);ch.update(cc)
    S=set(par)
    if not S or len(S)>13 or abundance(S)>=2:return
    assert Q%prod(roots)==0
    b={p:val(p+1,beta) for p in S};c={p:val(p+1,gamma) for p in S}
    path={}
    for p in S:
        u=p;V=set()
        while u is not None:V.add(u);u=par[u]
        path[p]=V
    T={p:{q for q in S if p in path[q]} for p in S};A={p:path[p]-{p} for p in S}
    t={p:sum(b[q] for q in path[p]) for p in S}
    mass=lambda S0:prod(beta**b[q]*gamma**c[q] for q in S0)
    M={p:mass(T[p]) for p in S};K=mass(S);W=sum(c.values());C=Q//prod(roots);FS=abundance(S)
    assert K==prod(roots)*FS
    for p in S:assert M[p]==p*abundance(T[p])
    level={p:levels(beta**t[p]*M[p],beta,d) for p in S}
    counts['local_forests']+=1;counts[kind+'_forests']+=1
    for B0 in subsets(sorted(S)):
        r=len(B0)
        if r<2:continue
        B=set(B0)
        if any(v!=w and v in path[w] for v in B for w in B):continue
        L=max(level[v] for v in B);E=F(K*beta**L,beta**d)
        assert E>=1
        U=set().union(*(T[v] for v in B));Wout=sum(c[u] for u in S-U)
        k={u:sum(u in A[v] for v in B) for u in S-U}
        own=(r-2)*sum(b[v] for v in B)+(r-1)*sum(b[u] for u in U-B)+sum((r-k[u])*b[u] for u in S-U)
        cross=(r-1)*W+Wout;lhs=beta**own*gamma**cross
        residual_product=prod(beta**sum(b[u] for u in S-(A[v]|T[v]))*gamma**sum(c[u] for u in S-T[v]) for v in B)
        assert residual_product==lhs*beta**sum(b[v] for v in B)
        assert lhs<=E**r
        assert beta**((r-2)*sum(b[v] for v in B))*gamma**((r-1)*W)<=E**r
        counts['antichain_budgets']+=1
        if kind=='quotient':assert lhs*C**r < (2*beta**L)**r and L>0
        if transfer is not None:
            X,Y,c0=transfer
            if beta==2:assert F(5**((r-1)*X+c0),1)<=F(2**(r*L)*5**(r*X),2**(r*Y))
            else:assert 5**(r*X)<=5**(r*L)*2**Y
            counts['full_transfer_width_checks']+=1
        if r!=2:continue
        v,w=B0;common=A[v]&A[w];residual=sum(b[u] for u in S-(common|B))
        assert beta**residual*gamma**W<=E**2 and beta**abs(b[v]-b[w])<=E
        counts['pair_budgets']+=1
        if kind not in ('quotient','full'):continue
        I=S-(path[v]|path[w]);FI=abundance(I);z=d-sum(b.values());h=min(b[v],b[w]);hm=max(b[v],b[w]);MI=mass(I)
        assert 0<=z<=3*L+2 and MI<beta**(2*L+2) and FI.denominator<=MI
        assert gamma**W<beta**(2*L+2)
        if beta**h>=4:assert 0<FS-FI<24*F(1,beta**h)
        TT=F(C*gamma**W,beta**z)
        if kind=='full':
            assert FS==TT/(1+F(1,beta**n)) and TT>1 and TT!=FI
            assert abs(TT-FI)>=F(1,beta**(5*L+4))
            assert h<=5*L+8 and hm<=6*L+8 and mass(S-common)<beta**(13*L+18)
            counts['full_source_pair_caps']+=1
            continue
        m=n-d
        assert C<2*beta**L and TT<2 and FS==TT*(1+F(1,beta**m))/(1+F(1,beta**n))
        Rm=TT*(1+F(1,beta**m));assert Rm>1 and Rm!=FI
        assert abs(Rm-FI)>=F(1,beta**(5*L+4+m))
        if TT!=FI:assert abs(TT-FI)>=F(1,beta**(5*L+4))
        else:assert TT==1 and not I and beta==2 and C==1 and W==z==0
        if TT==1 and not I:
            assert beta==2 and not ch[v] and not ch[w]
            assert h<=3*L+4 and m<=3*L+2
            counts['actual_pure_two_path_cases']+=1
        assert h<=10*L+16 and hm<=11*L+16 and mass(S-common)<beta**(23*L+34)
        if not common:assert n<36*L+51
        counts['quotient_pair_caps']+=1
    if kind=='quotient':
        B={v for v in S if level[v]==0}
        assert all(v in path[w] or w in path[v] for v in B for w in B)
        counts['zero_level_chain_checks']+=1
        if B:counts['nonempty_zero_level']+=1

for beta in (2,5):
    for n in range(3,31):
        for m in range(1,n//3+1):
            if n%m or n//m%2==0:continue
            Q=(beta**n+1)//(beta**m+1);counts['quotient_inputs']+=1
            roots=[]
            for p,k in factor(Q).items():
                if p in (2,5) or k!=1:continue
                try:tree(p)
                except ValueError:continue
                roots.append(p)
            for R in subsets(roots):
                if R:check(beta,n,n-m,Q,R,'quotient')
    Z=sp.Symbol('z')
    for n in range(1,19):
        Q=int(sp.cyclotomic_poly(2*n,Z).subs(Z,beta));d=int(sp.totient(2*n));counts['primitive_inputs']+=1
        roots=[]
        for p,k in factor(Q).items():
            if p in (2,5) or k!=1:continue
            try:tree(p)
            except ValueError:continue
            roots.append(p)
        for R in subsets(roots):
            if R:check(beta,n,d,Q,R,'primitive')

for a,e in [(2,1),(6,1),(18,4)]:
    fs=[];P=set()
    for beta,n in ((2,a),(5,e)):
        roots=[p for p in factor(beta**n+1) if p not in (2,5)];S=set()
        for p in roots:
            pp,_=tree(p);assert not P.intersection(pp);P.update(pp);S.update(pp)
        fs.append((roots,S))
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    c0=val(2**a+1,5);X=c0+sum(val(p+1,5) for p in fs[0][1]);Y=sum(val(p+1,2) for p in fs[1][1])
    assert 2**Y<5**X<2**(Y+1)
    for (beta,n),(roots,S) in zip(((2,a),(5,e)),fs):check(beta,n,n,beta**n+1,roots,'full',(X,Y,c0))
    counts['known_exact_E_controls']+=1

# Independent pure-chain algebra; composite labels permitted only here.
for h1 in range(2,12):
    for h2 in range(h1+1,15):
        for A1 in ((),(1,),(2,3)):
            for A2 in ((),(1,2),(3,)):
                for common in ((),(1,),(2,1,3)):
                    def branch(h,aa):
                        p=2**h-1;H=h;alpha=F(1);s=0
                        for j in aa:p=2**j*p-1;H+=j;s+=j;alpha+=F(1,2**s)
                        return p,H,alpha
                    p,H1,c1=branch(h1,A1);q,H2,c2=branch(h2,A2)
                    d=H1+H2;r=p*q;tail=F(0)
                    for j in common:r=2**j*r-1;d+=j;tail+=F(1,2**d)
                    z1=c1*F(1,2**h1);z2=c2*F(1,2**h2);s=z1+z2
                    assert F(r,2**d)==1-s+z1*z2-tail
                    assert 0<=z1*z2-tail<=s*s/4 and 0<s<1
                    counts['synthetic_pure_two_path_formulas']+=1
for L in range(201):
    B0=5*L+4
    for beta in (2,5):
        assert F(2,beta**3)+F(24,beta**7)<1
        assert F(3,beta**3)+F(24,beta**7)<1
        assert 26<beta**5 and 3*L+4<2*B0+9
        counts['explicit_constant_checks']+=1
counts['actual_pure_two_path_cases']+=0
print(json.dumps({'status':'PASS','scope':'local distinct-label forests (quotient n<=30, primitive n<=18), three known E controls outside H2, synthetic pure-chain formulas; no universal proof by tests','counts':dict(sorted(counts.items()))},indent=2,sort_keys=True))
