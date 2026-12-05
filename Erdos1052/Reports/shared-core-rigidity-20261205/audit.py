"""Exact regressions, not a proof by testing or a search for H2 solutions."""
import json, itertools, random
from fractions import Fraction
from functools import lru_cache
from math import prod
from sympy import factorint

@lru_cache(None)
def row(p):
    f = factorint(p+1)
    h,w=f.pop(2,0),f.pop(5,0)
    assert h>=1
    return h,w,tuple((int(q),int(k)) for q,k in f.items())

def tree(p,seen):
    if p in seen: raise ValueError('duplicate ordinary supply')
    seen.add(p)
    h,w,children=row(p)
    for q,k in children:
        if k!=1: raise ValueError('repeated ordinary supply')
        tree(q,seen)

def source(beta,n):
    gamma=7-beta
    f=factorint(beta**n+1); c=int(f.pop(gamma,0)); roots=tuple(int(p) for p in f)
    if any(k!=1 for k in f.values()):return None
    seen=set()
    try:
        for r in roots:tree(r,seen)
    except ValueError:return None
    return c,roots,frozenset(seen)

def desc(p):
    s=set();tree(p,s);return frozenset(s)

def mul(f,g):
    h={}
    for a,x in f.items():
        for b,y in g.items():
            assert a&b==0
            h[a|b]=h.get(a|b,0)+x*y
    return {a:x for a,x in h.items() if x}

def addconst(f,x):
    g=f.copy();g[0]=g.get(0,0)+x
    return {a:y for a,y in g.items() if y}

def poly(beta,src,R):
    c,roots,S=src
    idx={r:1<<i for i,r in enumerate(R)}
    const=set();mult=1
    def sub(p):
        nonlocal mult
        if p in idx:return {idx[p]:1}
        h,w,ch=row(p);M=2**h*5**w
        f={0:M}
        for q,k in ch:
            assert k==1
            f=mul(f,sub(q))
        if set(f)=={0}:const.add(p)
        mult*=M+1
        return addconst(f,-1)
    f={0:(7-beta)**c}
    for r in roots:f=mul(f,sub(r))
    return f,const,(7-beta)**c*mult

def ev(f,R):return sum(c*prod(r for i,r in enumerate(R) if mask>>i&1) for mask,c in f.items())
def F(S):return prod((Fraction(p+1,p) for p in S),start=Fraction(1))
def charges(beta,S):
    h=sum(row(p)[0] for p in S);w=sum(row(p)[1] for p in S)
    return (h,w) if beta==2 else (w,h)

def check_sources():
    counts={'source_inputs':0,'local_sources':0,'common_pairs':0,'affine_cases':0,'affine_threshold':0,'multi_cases':0,'identity_cases':0,'nonexceptional_large_pairs':0,'subset_gap_cases':0,'coefficient_checks':0}
    examples=[]
    for beta in (2,5):
        srcs={}
        for n in range(1,61):
            counts['source_inputs']+=1;s=source(beta,n)
            if s is not None:
                srcs[n]=s;counts['local_sources']+=1
        for n,m in itertools.combinations(srcs,2):
            sn,sm=srcs[n],srcs[m];I=sn[2]&sm[2]
            if not I:continue
            counts['common_pairs']+=1;d=m-n;scale=beta**d
            for r in sorted(I):
                counts['affine_cases']+=1
                f,On,_=poly(beta,sn,[r]);g,Om,_=poly(beta,sm,[r]);A=f[1];B=-f.get(0,0);C=g[1];D=-g.get(0,0)
                assert 0<=B<A and 0<=D<C
                assert A*r-B==beta**n+1 and C*r-D==beta**m+1
                assert (C-scale*A)*r==D+1-scale*(B+1)
                if C!=scale*A: assert r*r-1<beta**m+scale
                if r*r>=beta**m+scale+1:
                    counts['affine_threshold']+=1
                    assert C==scale*A and D+1==scale*(B+1) and On==Om
            R=sorted(I-set(q for p in I for q,k in row(p)[2]))
            assert R and frozenset().union(*(desc(r) for r in R))==I
            f,Kn,Bn=poly(beta,sn,R);g,Km,Bm=poly(beta,sm,R)
            full=(1<<len(R))-1
            for (s,p,K,Bnd) in ((sn,f,Kn,Bn),(sm,g,Km,Bm)):
                H,W=charges(beta,s[2]-I)
                assert Fraction(p[full])==Fraction(beta**H*(7-beta)**(W+s[0]))/F(K)
                assert sum(map(abs,p.values()))<=Bnd
                counts['coefficient_checks']+=1
            assert ev(f,R)==beta**n+1 and ev(g,R)==beta**m+1
            counts['multi_cases']+=1
            P=g.copy()
            for k,x in f.items():P[k]=P.get(k,0)-scale*x
            P=addconst(P,scale-1);assert ev(P,R)==0
            large=(beta==2 and n>=14 and sn[0]<=2 and sm[0]<=2) or (beta==5 and n>=41 and n%8 and m%8)
            exc=beta==2 and d==1 and len(sm[1])==1 and sm[0]==0
            if not P:
                counts['identity_cases']+=1
                assert Kn==Km==set()
                if large:assert exc
                examples.append([beta,n,m,len(R)])
            else:
                if large and not exc:counts['nonexceptional_large_pairs']+=1
                bound=Bm+scale*Bn+scale-1
                assert sum(map(abs,P.values()))<=bound
                vals=sorted(prod(r for i,r in enumerate(R) if k>>i&1) for k in P)
                assert len(vals)>=2 and vals[-1] <= (bound-1)*vals[-2]
                counts['subset_gap_cases']+=1
    return counts,examples

def affine_profiles():
    cases=eq=large=0
    for beta in (2,5):
        for n in range(1,11):
            for d in range(1,6):
                f=beta**n+1;g=beta**(n+d)+1;s=beta**d
                for r in range(2,121):
                    # All integer A satisfying 0<=Ar-f<A; sample endpoints and midpoint.
                    lo=(f+r-1)//r;hi=(f-1)//(r-1)
                    l2=(g+r-1)//r;h2=(g-1)//(r-1)
                    if lo>hi or l2>h2:continue
                    for A,C in itertools.product({lo,hi,(lo+hi)//2},{l2,h2,(l2+h2)//2}):
                        B=A*r-f;D=C*r-g;assert 0<=B<A and 0<=D<C
                        cases+=1
                        if C==s*A: eq+=1;assert D+1==s*(B+1)
                        else:assert r*r-1<g-1+s
                        if r*r>=g+s:large+=1;assert C==s*A
        for t in range(2,41):
            # Exact affine identity above square-root threshold; synthetic only.
            r=beta**t+1;A=beta;C=beta**2;n=t+1;m=t+2
            assert A*r-(A-1)==beta**n+1 and C*r-(C-1)==beta**m+1
            assert r*r>=beta**m+beta+1
            cases+=1;eq+=1;large+=1
    return {'affine_integer_profiles':cases,'affine_identity_profiles':eq,'affine_large_profiles':large}

def rank_one(P,k,mask):
    # Rank-one coefficient flattening iff separated-variable product at this bipartition.
    entries={(a&mask,a&~mask):x for a,x in P.items()}
    i0,j0=next(iter(entries));v0=entries[i0,j0]
    rows={i for i,j in entries};cols={j for i,j in entries}
    return all(entries.get((i,j),0)*v0==entries.get((i,j0),0)*entries.get((i0,j),0) for i in rows for j in cols)

def partitions():
    rng=random.Random(1052);profiles=checks=0
    for k in range(2,8):
        full=(1<<k)-1
        for _ in range(80):
            mask=rng.randrange(1,full);other=full^mask
            A={i:rng.randrange(-5,6) for i in range(full+1) if i&~mask==0};B={i:rng.randrange(-5,6) for i in range(full+1) if i&~other==0}
            A[mask]=1;B[other]=1
            A={i:x for i,x in A.items() if x};B={i:x for i,x in B.items() if x}
            U=mul(A,B);assert rank_one(U,k,mask)
            lam=rng.choice([-3,-2,2,3]);mu=rng.choice([-3,-1,1,3]);V=addconst({i:lam*x for i,x in U.items()},mu)
            profiles+=1
            for p in range(1,full):
                if not p&1:continue
                assert not rank_one(V,k,p)
                checks+=1
    return {'partition_profiles':profiles,'partition_flattenings':checks}

if __name__=='__main__':
    c,examples=check_sources();c.update(affine_profiles());c.update(partitions())
    print(json.dumps({'counts':c,'local_identity_examples':examples,'scope':'Local source trees and synthetic integer/polynomial profiles, not actual H2 solutions.'},sort_keys=True,indent=2))
