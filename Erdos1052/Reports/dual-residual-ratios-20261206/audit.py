"""Exact regressions for dual residuals; relaxed fixtures are not H2 solutions."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm, prod
import json
import sympy as sp

C = Counter()

def val(x,p):
    assert x>0
    n=0
    while x%p==0:
        x//=p;n+=1
    return n

@lru_cache(None)
def fac(x):
    return {int(p):int(e) for p,e in sp.factorint(x).items()}

def subsets(xs):
    xs=tuple(xs)
    for i in range(len(xs)+1):yield from combinations(xs,i)

def abundance(S):
    return prod((F(p+1,p) for p in S),start=F(1))

@lru_cache(None)
def tree(p):
    par={};ch={}
    def walk(v,parent):
        if v in par:raise ValueError('collision')
        fs=fac(v+1);cs=tuple(sorted(q for q in fs if q not in (2,5)))
        if any(fs[q]!=1 for q in cs):raise ValueError('repeated child')
        par[v]=parent;ch[v]=cs
        for q in cs:walk(q,v)
    walk(p,None)
    return par,ch

def forest(roots):
    par={};ch={}
    for p in roots:
        pp,cc=tree(p)
        if set(par)&set(pp):raise ValueError('collision')
        par.update(pp);ch.update(cc)
    if len(par)>14 or abundance(par)>=2:raise ValueError('size or abundance')
    return tuple(roots),par,ch

def actual_source(beta,n):
    Q=beta**n+1;gamma=7-beta
    fs=fac(Q);roots=[p for p in fs if p not in (2,5)]
    if any(fs[p]!=1 for p in roots):raise ValueError('repeated root')
    host=forest(roots);S=set(host[1]);H=sum(val(p+1,beta) for p in S)
    W=sum(val(p+1,gamma) for p in S);d=n-H;k=val(Q,gamma)+W
    if d<=0 or not beta**d<gamma**k<2*beta**d:raise ValueError('budget')
    return host,d,k

def ideals(p,ch):
    yield frozenset()
    for ss in product(*(tuple(ideals(q,ch)) for q in ch[p])):
        yield frozenset({p}).union(*ss)

def ratio_data(beta,d,k,h,w,R):
    gamma=7-beta;t=gamma**k-beta**d;j=k-w
    M=beta**h*gamma**w;D=M-R;u=gamma**j*R-beta**(d+h)
    assert d>=1 and k>=1 and j>=0 and 1<=u<beta**(d+h)
    assert gcd(R,10)==1 and 0<=D and 2*D<M
    assert u+gamma**j*D==beta**h*t
    assert gcd(t,10)==1 and gcd(u,beta)==1
    g=gcd(u,D);x=D//g;y=u//g;L=max(x,y);q=t//g
    assert t%g==0 and gcd(g,R)==1 and gcd(x,y)==1
    assert q*beta**h==y+gamma**j*x and val(y+gamma**j*x,beta)==h
    assert q*R==gamma**w*y+beta**d*x
    assert q*M<=2*gamma**k*L and 2*g*gamma**k*L>=t*M
    assert F(D,M)==F(t*x,gamma**w*y+gamma**k*x)
    # Remove every terminal-residual prime power supported at a surviving root.
    rest=t
    while gcd(rest,R)>1:rest//=gcd(rest,R)
    tR=t//rest
    assert 2*gamma**k*L>=tR*M
    C['ratio_identities']+=1
    if g>1:C['nontrivial_cancellations']+=1
    if g>1 and D>100 and u>100:C['both_large_nontrivial_cancellations']+=1
    return (h,w,M,D,u,g,x,y,L,R)

def check_forest(beta,host,d,k,actual=False):
    gamma=7-beta;t=gamma**k-beta**d;roots,par,ch=host;S=set(par)
    H={p:val(p+1,beta) for p in S};W={p:val(p+1,gamma) for p in S}
    assert sum(W.values())<=k
    ac=tuple(frozenset().union(*aa) for aa in product(*(tuple(ideals(p,ch)) for p in roots)))
    data={};uniq={};ratios={}
    for A in ac:
        I=S-A;h=sum(H[p] for p in I);w=sum(W[p] for p in I)
        R=prod(p for p in I if par[p] not in I)
        z=ratio_data(beta,d,k,h,w,R);data[A]=z
        h,w,M,D,u,g,x,y,L,R=z
        assert F(M,R)==abundance(I)
        assert (w,x,y) not in uniq or uniq[w,x,y]==A
        uniq[w,x,y]=A;ratios.setdefault((x,y),[]).append((h,w,A))
        if I:
            leaves=[p for p in I if not ch[p]];ell=len(leaves)
            assert ell>=1
            for p in leaves:assert D*(p+1)>=M
            assert (2*D)**ell>=ell**ell*M**(ell-1)
            assert D**ell>=M**(ell-1)
            if D*D<M:assert ell==1
            # Exact one-half test on normalized forward deficit near the maximum.
            gap=F(beta**h*t-u,beta**h*t)
            if gap*gap*M<=1:assert ell==1
            C['leaf_mass_checks']+=1
        C['actual_cuts' if actual else 'relaxed_cuts']+=1
    for rr,rows in ratios.items():
        for (h,w,A),(h2,w2,B) in combinations(rows,2):
            assert w!=w2
            H0=min(h,h2)
            if H0>0:assert (pow(gamma,abs(w-w2),beta**H0)-1)%beta**H0==0
            C['equal_ratio_spacing']+=1
    for H0 in range(1,min(14,sum(H.values())+1)):
        for K0 in (1,2,3,5,10,50):
            if K0*K0>=beta**H0:continue
            selected=[A for A,z in data.items() if z[3]>0 and z[0]>=H0 and z[8]<=K0]
            assert len({data[A][1] for A in selected})==len(selected)
            C['high_own_charge_ratio_counts']+=1
    for A,z in data.items():
        I=S-A;available=tuple(sorted(p for p in I if par[p] not in I))
        h,w,M,D,u,g,x,y,L,R=z
        for p in available:
            z1=data[A|{p}];h1,w1,M1,D1,u1,g1,x1,y1,L1,R1=z1
            m0=beta**H[p]*gamma**W[p]
            assert beta**H[p]*u1==u+gamma**(k-w)*R//p
            assert D==m0*D1+R//p
            assert gcd(u,u1)==gcd(D,D1)==1
            assert t%(g*g1)==0
            assert 4*gamma**(2*k)*L*L1>=t*M*M1
            C['adjacent_dual_coprimality']+=1
        if len(available)>=2:
            for B in subsets(available):
                if len(B)<2:continue
                zz=[data[A|{p}] for p in B];r=len(B)
                for (p,zp),(q,zq) in combinations(zip(B,zz),2):
                    assert abs(p-q)%gcd(zp[4],zq[4])==0
                    assert abs(p-q)%gcd(zp[3],zq[3])==0
                    C['frontier_pair_gcd_checks']+=1
                V=prod(lcm(*(B[i]-B[j] for j in range(i))) for i in range(1,r))
                assert prod(zp[5] for zp in zz)<=t*V
                assert 2**r*gamma**(k*r)*V*prod(zp[8] for zp in zz)>=t**(r-1)*prod(zp[2] for zp in zz)
                C['frontier_product_budgets']+=1
    return data

for beta in (2,5):
    for n in range(1,37):
        try:host,d,k=actual_source(beta,n)
        except ValueError:
            C['rejected_local_sources']+=1;continue
        check_forest(beta,host,d,k,True);C['admitted_local_sources']+=1

# Many complete but not necessarily sourced prime forests, with a relaxed
# transfer target between their abundance and 2. Arithmetic generality only.
for beta in (2,5):
    gamma=7-beta
    for roots in subsets((7,19,31,79,127,199)):
        if not roots:continue
        host=forest(roots);f=abundance(host[1]);W=sum(val(p+1,gamma) for p in host[1]);found=0
        for k in range(max(1,W),61):
            d=0
            while beta**(d+1)<gamma**k:d+=1
            if d<1 or not f<F(gamma**k,beta**d)<2:continue
            check_forest(beta,host,d,k);C['relaxed_forest_profiles']+=1
            found+=1
            if found==2:break

# Larger integer fixtures, no source or primality claim for R.
for beta in (2,5):
    gamma=7-beta
    for k in range(2,37):
        d=0
        while beta**(d+1)<gamma**k:d+=1
        if d<1 or not beta**d<gamma**k<2*beta**d:continue
        for h in (1,5,10,20,40):
            for w in (0,k//3,k):
                M=beta**h*gamma**w;t=gamma**k-beta**d
                Dmax=(beta**h*t-1)//gamma**(k-w)
                for D in {1,3,7,Dmax//4,Dmax//2,Dmax-1,Dmax}:
                    if D<=0 or D>=M or 2*D>=M or D>Dmax or gcd(M-D,10)!=1:continue
                    ratio_data(beta,d,k,h,w,M-D);C['large_arithmetic_fixtures']+=1

# Independent exact E controls, outside original H2.
for a,e in ((2,1),(6,1),(18,4)):
    f2,d2,k2=actual_source(2,a);f5,d5,k5=actual_source(5,e)
    S2=set(f2[1]);S5=set(f5[1]);P=S2|S5
    assert not S2&S5
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    assert k2==d5 and k5==d2+1
    t2=5**k2-2**d2;t5=2**k5-5**d5
    assert t2+t5==2**d2 and gcd(t2,t5)==1
    dA=check_forest(2,f2,d2,k2,True);dB=check_forest(5,f5,d5,k5,True)
    for z1,z2 in product(dA.values(),dB.values()):
        assert gcd(z1[5],z2[5])==1
        C['cross_source_cancellation_checks']+=1
    C['known_exact_E_controls']+=1

# Conservative exact checks of the numerical constants used with published
# logarithmic-form estimates; not numerical verification of those theorems.
assert 19*35**6*8*6*4 < 10**13
assert 14*30**5*32*2*3 < 10*10**10
C['analytic_constant_checks']+=2
print(json.dumps({'status':'PASS','scope':'Exact integer/Fraction arithmetic; locally admitted complete sources, relaxed complete prime forests, and large integer controls; no H2 solutions or proof by testing.', 'counts':dict(sorted(C.items()))},indent=2))
