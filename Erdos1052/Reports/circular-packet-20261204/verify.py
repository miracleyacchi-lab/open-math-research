#!/usr/bin/env python3
"""Exact arithmetic regressions for the circular-cut packet theorem.
Not a finite search for H2 and not a proof of the universal theorem.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, prod
import json, random
import sympy as sp

def clean(a): return {i:v for i,v in a.items() if v}
def add(a,b,scale=1):
    c=Counter(a)
    for i,v in b.items(): c[i]+=scale*v
    return clean(c)
def mul(a,b):
    c=Counter()
    for i,v in a.items():
        for j,w in b.items(): c[i+j]+=v*w
    return clean(c)
def shift(a,j,c): return clean({i+j:v*c for i,v in a.items()})
def val(a,x): return sum(v*x**i for i,v in a.items())
def norm(a): return sum(abs(v) for v in a.values())
def positive_gap(H,exps):
    rs=sorted({t%H for t in exps})
    pairs=[(rs[i+1]-rs[i],rs[i+1]) for i in range(len(rs)-1)]+[(H+rs[0]-rs[-1],rs[0])]
    g,c=max(pairs)
    return g,c,len(rs)
def compress(poly,H,c,beta):
    out=Counter()
    for t,v in poly.items():
        q,r=divmod(t+H-c,H)
        out[q]+=v*beta**r
    return clean(out)
def nearest(h,H):
    j=(2*h+H)//(2*H)
    return j,h-j*H

def paths(nodes):
    children={c for _,_,cs in nodes for c in cs}
    roots=[i for i in range(len(nodes)) if i not in children]
    selected={cs[0] for _,_,cs in nodes if cs}
    lengths=[]
    for i in range(len(nodes)):
        if i in selected:continue
        m=1; j=i
        while nodes[j][2]: j=nodes[j][2][0];m+=1
        lengths.append(m)
    assert sum(lengths)==len(nodes)
    return roots,lengths

def tree_poly(nodes,H,beta,gamma,c=1):
    roots,lens=paths(nodes)
    E=[]; polys=[]; labels=[]; major=[]; R=0; degree=0
    for i,(h,w,cs) in enumerate(nodes):
        assert all(j<i for j in cs) and h>=0 and w>=0
        j,delta=nearest(h,H);R+=abs(delta)+3*w;degree+=j
        e=max(0,-delta)+sum(E[k] for k in cs)
        P={0:1}
        for k in cs:P=mul(P,polys[k])
        P=add(shift(P,j,beta**max(0,delta)*gamma**w),{0:beta**e},-1)
        p=beta**h*gamma**w*prod(labels[k] for k in cs)-1
        assert p>1 and val(P,beta**H)==beta**e*p
        u=beta**max(0,delta)*gamma**w*prod(major[k] for k in cs)+1
        assert F(norm(P),beta**e)<=u
        labels.append(p); E.append(e);polys.append(P);major.append(u)
    P={0:c}
    for k in roots:P=mul(P,polys[k])
    E0=sum(E[k] for k in roots);G=prod(l+1 for l in lens)
    assert len(lens)==sum(not cs for _,_,cs in nodes)
    assert max(P,default=0)==degree
    assert norm(P)<=c*beta**R*G
    A=c*prod(labels[k] for k in roots)
    assert val(P,beta**H)==beta**E0*A
    return P,E0,R,G,A,degree,len(lens),labels

@lru_cache(None)
def fac(n):
    fs={int(p):int(e) for p,e in sp.factorint(n).items()}
    assert prod(p**e for p,e in fs.items())==n
    # All source values used are below 2**64. Independently check
    # factor labels with the deterministic 64-bit MR basis.
    assert all(isprime64(p) and sp.isprime(p) for p in fs)
    return fs

def isprime64(n):
    if n<2:return False
    assert n<2**64
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:return n==p
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        a%=n
        if not a:continue
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def forest(A,beta,gamma):
    seen=set();nodes=[];labels=[]
    f=fac(A)
    if beta in f:return None
    c=gamma**f.get(gamma,0)
    def visit(p):
        if p in seen:raise ValueError
        seen.add(p);fs=fac(p+1);cs=[]
        for q,m in fs.items():
            if q in (beta,gamma):continue
            if m!=1:raise ValueError
            cs.append(visit(q))
        nodes.append((fs.get(beta,0),fs.get(gamma,0),cs));labels.append(p)
        return len(nodes)-1
    try:
        for p,m in f.items():
            if p==gamma:continue
            if m!=1:raise ValueError
            visit(p)
    except ValueError:return None
    if c>25 or prod((F(p+1,p) for p in labels),start=F(1))>=2:return None
    return nodes,c,labels

def uv_primitive(b,d):
    U={0:1};V={0:1}
    for v in sp.divisors(d):
        mu=int(sp.mobius(d//v));factor={0:1,b*int(v):1}
        if mu==1:U=mul(U,factor)
        elif mu==-1:V=mul(V,factor)
    return U,V

def check_packet(beta,n,U,V,kind,d):
    gamma=7-beta;A,rem=divmod(val(U,beta),val(V,beta));assert rem==0
    ret=forest(A,beta,gamma)
    if ret is None:return Counter()
    nodes,c,labels=ret
    assert sum(h for h,w,cs in nodes)<=n+1
    stats=Counter({kind+'_packets':1})
    for H in range(2,n+1):
        P,E,R,G,a,degree,L,actual=tree_poly(nodes,H,beta,gamma,c)
        assert a==A and actual==labels and L<=R+1
        if beta==5:assert L<=R//3
        g,c0,s=positive_gap(H,set(U)|set(V));width=H-g
        assert H<=s*g
        U1=compress(U,H,c0,beta);V1=compress(V,H,c0,beta)
        x=beta**H
        assert val(U1,x)==beta**(H-c0)*val(U,beta)
        assert val(V1,x)==beta**(H-c0)*val(V,beta)
        assert norm(U1)<=beta**width*norm(U) and norm(V1)<=beta**width*norm(V)
        Z=add(mul(P,V1),shift(U1,0,beta**E),-1)
        assert val(Z,x)==0
        if degree:
            assert Z and norm(Z)>=x+1
            assert norm(Z)<=beta**(R+width)*(c*G*norm(V)+norm(U))
            assert beta**g<beta**R*(c*G*norm(V)+norm(U))
            stats['nonconstant_controls']+=1
        else:
            assert A<=c*beta**R
            stats['constant_controls']+=1
        ell=lambda v:v.bit_length()
        N=len(nodes)
        if kind=='quotient':
            D=L*ell(N+1)+ell(2*c+2)
            assert H<s*(R+D)
            if n%H==0 or d%H==0:assert H<2*(R+D)
            if n%H==d%H==0:assert H<R+D
            stats['quotient_gap_controls']+=1
        else:
            b=n//d;k=len(sp.factorint(d));m=n//prod(sp.factorint(d));T=2**max(0,k-1)
            D=L*ell(N+1)+T+ell(3*c+2)
            assert (degree>0 and g<R+D) or (degree==0 and beta**(b*int(sp.totient(d)))<3*c*beta**R)
            if m%H==0:assert H<R+D
            if gcd(H,m)>1:assert gcd(H,m)<R+D
            stats['primitive_gap_controls']+=1
            stats['primitive_aligned_controls']+=m%H==0
    return stats

def main():
    stats=Counter();rng=random.Random(10521204)
    # All integer quotients and dyadic-layer primitive factors within
    # the small deterministic test ranges. Not all are actual balances.
    for beta in (2,5):
        for n in range(1,23):
            for d in sp.divisors(n):
                if n//d>=3 and n//d%2: stats.update(check_packet(beta,n,{0:1,n:1},{0:1,int(d):1},'quotient',int(d)))
            b=n&-n;d=n//b
            U,V=uv_primitive(b,d)
            stats.update(check_packet(beta,n,U,V,'primitive',d))
    # More actual source divisors from known balances, even when the
    # full source exponent is larger than the small default range.
    for beta,n in ((2,2),(2,6),(2,18),(5,1),(5,4)):
        A=beta**n+1;ret=forest(A,beta,7-beta);assert ret is not None
        nodes,c,labels=ret
        assert sum(h for h,w,cs in nodes)<=n+1
        stats['known_source_controls']+=1
    # Arbitrary residue covers, independently check every possible cut.
    for H in range(2,91):
        for _ in range(40):
            exps=[rng.randrange(0,4*H) for _ in range(rng.randrange(1,13))]
            g,c,s=positive_gap(H,exps)
            assert H-g==max((t-c)%H for t in exps)
            assert H-g==min(max((t-z)%H for t in exps) for z in range(H))
            assert H<=s*g
            stats['circular_cover_controls']+=1
    # Arbitrary positive-label branching forests, not necessarily prime.
    # Tests only the polynomial identity and majorant, not primality consequences.
    for _ in range(600):
        beta=rng.choice((2,5)); gamma=7-beta;H=rng.randrange(2,15); nodes=[]; roots=[]
        for i in range(rng.randrange(1,10)):
            cs=rng.sample(roots,rng.randrange(0,min(3,len(roots))+1))
            roots=[r for r in roots if r not in cs]+[i]
            h=rng.randrange(0,18);w=rng.randrange(0,4)
            if beta==2:h=max(1,h)
            else:w=max(1,w)
            if not cs and beta**h*gamma**w<3:
                if beta==2:h=2
                else:w=2
            nodes.append((h,w,cs))
        tree_poly(nodes,H,beta,gamma)
        stats['branching_norm_controls']+=1
    print(json.dumps(dict(sorted(stats.items())),indent=2))
if __name__=='__main__':main()
