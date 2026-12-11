#!/usr/bin/env python3
"""Exact regression tests for the bounded-leaf local spectral gap theorem.
Synthetic trees and locally admissible source packets are NOT additional UPNs.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random
from functools import lru_cache
from sympy import factorint

counts=Counter()

def conv(a,b):
    c=Counter()
    for i,x in a.items():
        for j,y in b.items(): c[i+j]+=x*y
    return {i:x for i,x in c.items() if x}

def ceil_log2(n):
    assert n>=1
    return (n-1).bit_length()

def int_gap_bound(L,D,u,kappa=1):
    # Integer ceiling of the bound in the proof, without floating-point logs.
    return D+ceil_log2(12*kappa*L*((3*L+6)*(u+D+3))**(L-1))

def forest(weights,children,roots):
    h={}; w={}; pol={}; anti={}; paths={}; labels={}
    def rec(v):
        hv,wv=weights[v]
        p={0:5**wv}; aa={0:F(1)}
        h[v]=hv; w[v]=wv
        pp=2**hv*5**wv
        for j in children[v]:
            rec(j); p=conv(p,pol[j]); aa=conv(aa,anti[j]); h[v]+=h[j];w[v]+=w[j]; pp*=labels[j]
        p={i+hv:x for i,x in p.items()};p[0]=p.get(0,0)-1
        pol[v]={i:x for i,x in p.items() if x}; labels[v]=pp-1
        aa[h[v]]=aa.get(h[v],F(0))-F(1,5**w[v]);anti[v]={i:x for i,x in aa.items() if x}
        if not children[v]: paths[v]=[[v]]
        else:
            a=[p[:] for j in children[v] for p in paths[j]]
            a[0].append(v);paths[v]=a
        assert sum(x*2**i for i,x in pol[v].items())==labels[v]
        assert anti[v]=={h[v]-i:F(x,5**w[v]) for i,x in pol[v].items()}
        counts['recursive_reverse_identities']+=1
    P={0:1};A={0:F(1)};pp=[]
    for v in roots:
        rec(v);P=conv(P,pol[v]);A=conv(A,anti[v]);pp.extend(paths[v])
    H=sum(h[v] for v in roots);W=sum(w[v] for v in roots);L=len(pp)
    assert L>=1 and len(set(j for p in pp for j in p))==len(weights)
    assert A=={H-i:F(x,5**W) for i,x in P.items()}
    # Direct majorant by independent path choices, rather than antichains.
    major={0:1}
    for p in pp:
        assert all(h[i]<h[j] for i,j in zip(p,p[1:]))
        major=conv(major,{0:1,**{h[j]:1 for j in p}})
    for j,a in A.items():
        assert abs(a)<=major.get(j,0)<=comb(j+L-1,L-1)
        counts['coefficient_controls']+=1
    for den in (2,3,5,11):
        z=F(den-1,den)
        assert sum(abs(a)*z**i for i,a in A.items())<=(1-z)**(-L)
        counts['weighted_norms']+=1
    # First positive cross-charge vertices (descendants wholly protected).
    def shield(v):
        if weights[v][1]>0:return h[v]
        return sum(shield(j) for j in children[v])
    Hcross=sum(shield(v) for v in roots)
    if W:
        for j,a in A.items():
            if j<Hcross:
                assert (a*5**W).denominator==1 and int(a*5**W)%5==0
                counts['shielded_coefficients']+=1
    return P,A,H,W,L,pp,h,Hcross,labels

@lru_cache(None)
def tree_of(p):
    f=factorint(p+1);h=int(f.pop(2,0));w=int(f.pop(5,0))
    if h<1 or any(k!=1 for k in f.values()):return None
    we={p:(h,w)};ch={p:list(map(int,f))}
    for j in ch[p]:
        sub=tree_of(j)
        if sub is None:return None
        a,b=sub
        if set(a)&set(we):return None
        we.update(a);ch.update(b)
    return we,ch

def check_source(n,m):
    Q=(2**n+1)//(2**m+1) if m else 2**n+1
    assert Q*(2**m+1 if m else 1)==2**n+1
    f=factorint(Q);f.pop(5,0)
    if any(e!=1 for e in f.values()):return
    avail=[(int(p),tree_of(int(p))) for p in sorted(f)]
    avail=[(p,t) for p,t in avail if t is not None]
    # All subsets through six roots, plus the complete candidate root set.
    masks=[c for j in range(1,min(6,len(avail))+1) for c in combinations(avail,j)]
    if len(avail)>6:masks.append(tuple(avail))
    for chosen in masks:
        weights={};ch={};roots=[]
        for p,(a,b) in chosen:
            if set(a)&set(weights):break
            weights.update(a);ch.update(b);roots.append(p)
        else:
            ab=prod(F(p+1,p) for p in weights)
            if ab>=2:continue
            P,A,H,W,L,paths,heights,Hcross,labels=forest(weights,ch,roots)
            rootprod=prod(roots);assert Q%rootprod==0
            C=Q//rootprod;N=H+m;D=n-N;M=C*5**W;kappa=2 if m else 1
            assert Q*ab==M*2**H
            if C==1 and W==0:continue
            assert D>=1 and M<3*2**D
            B=conv(P,{0:1,m:1}) if m else P
            R=conv(A,{0:F(1),m:F(1)}) if m else A
            assert R=={N-i:F(x,5**W) for i,x in B.items()}
            assert C*sum(x*2**j for j,x in B.items())==2**n+1
            supp=sorted(R);assert supp[0]==0 and supp[-1]==N
            counts['actual_local_source_subsets']+=1
            # New abundance-based frontier bound, also for the C=1 case
            # where the polynomial's unprotected exact returns are real.
            base=2**m+1 if m else 1
            target=F(2**(n-H),base*M)
            assert 0<target<1 and 1/ab==target*(1+F(1,2**n))
            order=sorted(weights,key=lambda v:(heights[v],v))
            owner={v:i for i,path in enumerate(paths) for v in path}
            shift=ceil_log2((4*L+1)*base*M)
            z=[shift]*L;previous=0;Fs=F(1);seen=set();slow=0
            for j,v in enumerate(order):
                assert set(ch[v])<=seen
                assert Fs>target and Fs-target>=F(1,2**previous*base*M)
                assert 2**heights[v]<(4*L+1)*base*M*2**previous
                i=owner[v];new=heights[v]+shift
                if new<2**(L+1)*z[i]:slow+=1
                assert new>=z[i] and sum(z)-z[i]+new<2*sum(z)
                z[i]=new;previous+=weights[v][0];Fs*=F(v,v+1);seen.add(v)
                assert (L+1)*(j+1-slow)<=L*(j+1)
                counts['direct_frontier_controls']+=1
            assert previous==H and H<=sum(z)
            assert H<L*shift*2**((L+1)*slow)
            for j,a in R.items():
                assert abs(a)<=kappa*comb(j+L-1,L-1)
                counts['source_coefficient_controls']+=1
            for u,v in zip(supp,supp[1:]):
                J=C*sum(B[N-j]*2**(N-j) for j in supp if j>=v)
                assert (J-1)%2**(N-u)==0
                if C==1 and u>=Hcross:
                    if J==1:counts['unprotected_exact_returns']+=1
                    continue
                assert J!=1 and abs(J)>=2**(N-u)-1
                g=v-u;S=sum(comb(v+L-1,i) for i in range(L))
                assert F(2)**(g-D)<12*kappa*S
                assert F(2)**(g-D)<12*kappa*L*((3*L+6)*(u+D+3))**(L-1)
                counts['protected_gap_controls']+=1
            for t in range(1,(N if C>1 else min(N,Hcross))+1):
                s=sum(j<t for j in supp)
                pathprod=prod(1+sum(heights[v]<t for v in p) for p in paths)
                assert s<=kappa*pathprod
                assert t<kappa*pathprod*int_gap_bound(L,D,t,kappa)
                counts['local_density_controls']+=1

def main():
    rng=Random(105220261212)
    for n in range(1,19):
        for _ in range(40):
            ch={i:[] for i in range(n)};roots=[];we={i:(rng.randrange(1,9),rng.randrange(0,4)) for i in range(n)}
            for i in range(n):
                j=rng.randrange(-1,i) if i else -1
                if j<0:roots.append(i)
                else:ch[j].append(i)
            forest(we,ch,roots);counts['synthetic_forests']+=1
    # Verify the binomial-geometric convolution identity without an infinite sum:
    # summing truncated coefficients via the Vandermonde expansion.
    for L in range(1,13):
        for v in range(0,51):
            closed=sum(comb(v+L-1,i) for i in range(L))
            for k in range(0,15):
                assert comb(v+k+L-1,L-1)==sum(comb(v+L-1,L-1-i)*comb(k,i) for i in range(L))
                counts['vandermonde_controls']+=1
            assert sum(F(comb(v+k+L-1,L-1),2**k) for k in range(100))<2*closed
            counts['finite_tail_controls']+=1
    # Only locally valid source subforests, not conjecture witnesses.
    for n in range(1,67):
        check_source(n,0)
        for m in range(1,n):
            if n%m==0 and n//m>=3 and n//m%2:check_source(n,m)
    known=[6,60,90,87360,146361946186458562560000]
    for n in known:
        fac=factorint(n);assert prod(int(p)**int(e)+1 for p,e in fac.items())==2*n
        counts['known_upn']+=1
    print(dict(sorted(counts.items())))
    print('PASS: exact finite arithmetic; no general theorem is inferred from sampling.')
if __name__=='__main__':main()
