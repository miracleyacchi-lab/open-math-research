#!/usr/bin/env python3
"""Exact regression controls for refined packet compression (not a search for H2 solutions)."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod, isqrt
from random import Random
import json
from sympy import factorint, divisors, mobius, primerange, isprime

rng=Random(1052)

def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def value(a,x):
    z=0
    for c in reversed(a):z=z*x+c
    return z

def norm(a):return sum(map(abs,a))

def build(beta,H,vertices,c):
    gamma=7-beta; N=len(vertices); pol=[]; es=[]; ps=[]; us=[]; js=[]; ds=[]; paths=[]; childset=set()
    for h,w,children in vertices:
        j=(2*h+H)//(2*H); delta=h-j*H
        js.append(j);ds.append(delta);childset.update(children)
        E=max(0,-delta)+sum(es[i] for i in children)
        a=[1]
        for i in children:a=mul(a,pol[i])
        a=[0]*j+[x*beta**max(0,delta)*gamma**w for x in a];a[0]-=beta**E
        p=beta**h*gamma**w*prod(ps[i] for i in children)-1
        u=beta**max(0,delta)*gamma**w*prod(us[i] for i in children)+1
        assert p>0 and value(a,beta**H)==beta**E*p
        assert norm(a)<=beta**E*u
        pol.append(a);es.append(E);ps.append(p);us.append(u)
    roots=[i for i in range(N) if i not in childset]; P=[c]
    for i in roots:P=mul(P,pol[i])
    assert value(P,beta**H)==beta**sum(max(0,-d) for d in ds)*c*prod(ps[i] for i in roots)
    chosen={ch[0] for _,_,ch in vertices if ch}
    for top in range(N):
        if top in chosen:continue
        l=1;i=top
        while vertices[i][2]:i=vertices[i][2][0];l+=1
        paths.append(l)
    L=sum(not ch for _,_,ch in vertices); G=prod(l+1 for l in paths)
    assert len(paths)==L and sum(paths)==N
    D=sum(map(abs,ds)); W=sum(w for h,w,ch in vertices); R=D+3*W;B=R+1
    assert norm(P)<=c*beta**R*G
    if L<=B:
        assert G*B**B<=(B+N)**B
        n=sum(h for h,w,ch in vertices)
        assert H*sum(js)<=n+R and N<=R+sum(js)
        assert H*N<=2*H*B+n
        assert G*(H*B)**B<=(3*H*B+n)**B
    if beta==5:
        assert all(w>=1 for h,w,ch in vertices)
        assert norm(P)<=c*5**D*prod(2**w+1 for h,w,ch in vertices)<=c*5**D*3**W
    return P,R,B,D,W,L,G,N

@lru_cache(None)
def factor(z):
    f={int(p):int(k) for p,k in factorint(z).items()}
    assert prod(p**k for p,k in f.items())==z and all(isprime(p) for p in f)
    return f

def packet_forest(A,beta):
    gamma=7-beta;c=gamma**factor(A).get(gamma,0);seen=set();vertices=[]
    def add(p):
        if p in seen:raise ValueError('collision')
        seen.add(p);f=factor(p+1);children=[]
        for q,k in f.items():
            if q in (2,5):continue
            if k!=1:raise ValueError('square')
            children.append(add(q))
        vertices.append((f.get(beta,0),f.get(gamma,0),children));return len(vertices)-1
    try:
        for p,k in factor(A).items():
            if p in (2,5):continue
            if k!=1:raise ValueError('square')
            add(p)
    except ValueError:return None
    if c>25 or prod(F(p+1,p) for p in seen)>=2:return None
    return c,vertices

def supports(factors):
    s={0}
    for t in factors:s|={x+t for x in s}
    return s

def largest_gap(s,H):
    a=sorted({x%H for x in s});return max([b-a for a,b in zip(a,a[1:])]+[H+a[0]-a[-1]])

def actual():
    counts={'full':0,'quotient':0,'primitive':0}; scales=nonconstant=five=aligned=0
    for beta,limit in [(2,32),(5,18)]:
        for n in range(2,limit+1):
            cases=[('full',beta**n+1,[n],[],None)]
            for d in divisors(n):
                d=int(d)
                if n//d>=3 and n//d%2:cases.append(('quotient',(beta**n+1)//(beta**d+1),[n],[d],None))
            b=n&-n;d=n//b;rad=prod(factor(d));u=[];v=[]
            for f in divisors(d):
                mu=int(mobius(d//f))
                if mu==1:u.append(b*int(f))
                if mu==-1:v.append(b*int(f))
            top=prod(beta**t+1 for t in u);bottom=prod(beta**t+1 for t in v);assert top%bottom==0
            cases.append(('primitive',top//bottom,u,v,n//rad))
            for typ,A,u,v,m in cases:
                data=packet_forest(A,beta)
                if data is None:continue
                counts[typ]+=1;c,vertices=data; S=supports(u)|supports(v);nu=2**len(u);nv=2**len(v)
                assert sum(h for h,w,ch in vertices)<=n+1
                for H in range(2,n+1):
                    P,R,B,D,W,L,G,N=build(beta,H,vertices,c);scales+=1
                    assert L<=B and H*N<=2*H*B+n
                    g=largest_gap(S,H);nonconst=any(P[1:]);nonconstant+=nonconst
                    if nonconst:
                        assert beta**g<beta**R*(c*G*nv+nu)
                        assert beta**g*(H*B)**B<beta**R*(c*nv*(3*H*B+n)**B+nu*(H*B)**B)
                        if beta==5:assert 5**g<5**D*3**W*(c*nv+nu)
                    else:
                        assert A<=c*beta**R
                        if beta==5:assert A<=c*5**D*3**W
                    if beta==5:five+=1
                    if m is not None and m%H==0:
                        aligned+=1;assert g==H
                        T=2**max(0,len(factor(d))-1);assert T*T<=rad
    return dict(packets=counts,scales=scales,nonconstant=nonconstant,five_scales=five,aligned_scales=aligned)

def synthetic():
    count=neg=smallleaf=0
    for beta in (2,5):
        for _ in range(350):
            N=rng.randrange(1,13);H=rng.randrange(2,20);children=[[] for _ in range(N)]
            for i in range(N-1):
                if rng.randrange(4):children[rng.randrange(i+1,N)].append(i)
            verts=[]
            for ch in children:
                h=rng.randrange(1,36) if beta==2 else rng.randrange(0,36)
                w=rng.randrange(0,4) if beta==2 else rng.randrange(1,5)
                if not ch and beta**h*(7-beta)**w<=2:h+=1
                neg+=((2*h+H)//(2*H)*H>h);verts.append((h,w,ch))
            P,R,B,D,W,L,G,N=build(beta,H,verts,1)
            smallleaf+=L<=B;count+=1
    return dict(synthetic_forests=count,negative_offsets=neg,amgm_applicable=smallleaf)

def critical_constants():
    # Each row bounds B/H by b, log2(3+1/b) by t, and the leftover constant / H.
    rows=[('quotient',200,F(1,20),F(11,200),F(9,2),3,F(6,200)),
          ('full',400,F(1,10),F(41,400),F(15,4),2,F(6,400)),
          ('aligned_quotient_or_full',250,F(1,4),F(127,500),F(17,6),1,F(6,250)),
          ('aligned_primitive',1024,F(1,4),F(257,1024),F(17,6),1,F(1,32)+F(7,1024))]
    out={};ends=0
    for name,H0,r,b,t,s,extra in rows:
        assert b==r+F(1,H0) and (3+1/b)**t.denominator<2**t.numerator
        frac=s*(r+b*t+extra);assert frac<1
        out[name]={'H0':H0,'R_over_H':str(r),'upper_ratio':str(frac),'n_strict_cap':H0**2}
        for H in [H0,H0+1,2*H0,5*H0]+[rng.randrange(H0,4*H0) for _ in range(12)]:
            R=int(r*H);B=R+1;n=H*H
            # exact enlarged RHS; for primitive use integer T<=sqrt(H)
            extra_int=7+isqrt(H) if name=='aligned_primitive' else 6
            assert 2**H*(H*B)**(s*B)>=(2**(s*(R+extra_int)))*(3*H*B+n)**(s*B)
            ends+=1
    assert 3**10<5**7
    return out,ends

def relaxed():
    rows=[]
    for L in [20,50,100,250,1000]:
        hs=list(map(int,primerange(3,L+1)));n=sum(hs)+len(hs);hmin=isqrt(n-1)+1
        minratio=F(1000); tested=0
        for H in range(hmin,min(n,2*L)+1):
            R=sum(min(h%H,(-h)%H) for h in hs)+len(hs)
            assert 4*R>H;minratio=min(minratio,F(R,H));tested+=1
        if n>2*L:
            assert all(h<=L for h in hs) # H>2L => all residuals equal heights; R=n
            minratio=min(minratio,F(1))
        rows.append([L,len(hs),n,tested,str(minratio)])
    return rows

if __name__=='__main__':
    result=synthetic();result.update(actual());result['critical_caps'],result['critical_endpoint_checks']=critical_constants();result['relaxed_prime_exponent_profiles']=relaxed();print(json.dumps(result,indent=2))
