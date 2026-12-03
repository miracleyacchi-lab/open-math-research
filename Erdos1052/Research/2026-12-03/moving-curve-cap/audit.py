#!/usr/bin/env python3
"""Exact arithmetic controls, NOT a proof of the Subspace Theorem or a search for H2 solutions."""
from collections import defaultdict
from fractions import Fraction as F
from math import gcd, comb, isqrt, prod
import random, json
rng = random.Random(105220261203)


def clean(p): return {k: v for k,v in p.items() if v}
def height(p): return max(map(abs,p.values()), default=0)
def degree(p): return max((i+j for i,j in p), default=0)
def mul(p,q):
    r=defaultdict(int)
    for (i,j),a in p.items():
        for (k,l),b in q.items(): r[i+k,j+l]+=a*b
    return clean(r)
def ev(p,u,v): return sum((c*u**i*v**j for (i,j),c in p.items()), F(0))
def univar(c,z): return sum((v*z**i for i,v in c.items()), F(0))
def strip(p):
    """Strip uv-1 using one-variable diagonal polynomials."""
    assert p
    t=0
    while True:
        groups=defaultdict(dict)
        for (i,j),c in p.items(): groups[i-j][min(i,j)]=c
        if any(sum(g.values()) for g in groups.values()): return p,t
        q={}
        for k,g in groups.items():
            accum=0
            # (s-1)*q(s)=g(s): q_i=-sum_{j<=i}g_j.
            for i in range(max(g)):
                accum-=g.get(i,0)
                if accum: q[i+max(k,0),i+max(-k,0)]=accum
            assert accum==g[max(g)]
        assert q and mul(q,{(1,1):1,(0,0):-1})==p
        p=q;t+=1

def laurent(p,d):
    c=defaultdict(int)
    for (i,j),v in p.items(): c[d+i-j]+=v
    return clean(c)
def vp(n,p):
    assert n
    n=abs(n);a=0
    while n%p==0: n//=p;a+=1
    return a

def local_product(w,omit=0):
    assert w and all(w)
    arch=abs(sum(w))*prod(abs(x) for j,x in enumerate(w) if j!=omit)
    return F(arch, 2**sum(vp(x,2) for x in w)*5**sum(vp(x,5) for x in w))

def transfer(X,a,e):
    Y=(5**X).bit_length()-1
    assert a>=Y and e>=X and X>=1
    z=F(2**Y,5**X)
    u=z*(1+F(1,2**a));v=(1+F(1,5**e))/z
    assert F(1,2)<z<1 and 0<u<3 and 0<v<3 and u*v>1
    assert max(abs(u-z),abs(v-1/z))<F(2,5**X)
    assert u==F(2**a+1,2**(a-Y)*5**X)
    assert v==F(5**e+1,2**Y*5**(e-X))
    return Y,z,u,v

def check_poly(P,X,a,e):
    d=degree(P);h=height(P);assert d>=1 and h>=1
    Y,z,u,v=transfer(X,a,e)
    q,t=strip(P);hq=height(q);D=2*d
    assert hq<=(d+1)**t*h
    assert degree(q)+2*t==d
    assert ev(P,u,v)==(u*v-1)**t*ev(q,u,v)
    c=laurent(q,d);assert c and max(c)<=D
    assert height(c)<=(d+1)*hq
    rz=univar(c,z)
    assert rz==z**d*ev(q,z,1/z)
    C=2*comb(d+2,2)*d*3**(d-1)
    assert abs(rz-z**d*ev(q,u,v))<=F(C*hq,5**X)
    if ev(P,u,v)==0: assert abs(rz)<=F(C*hq,5**X)
    js=sorted(c);w=[c[j]*2**(j*Y)*5**((D-j)*X) for j in js]
    assert sum(w)==rz*5**(D*X)
    H=height(c)
    actual=local_product(w)
    assert actual<=2**D*abs(rz)*H**(len(w)-1)
    g=gcd(*w);primitive=[x//g for x in w]
    assert gcd(*primitive)==1 and local_product(primitive)<=actual
    return t,len(w)


def randompoly(d):
    while True:
        p=clean({(i,j):rng.randint(-99,99) for i in range(d+1) for j in range(d+1-i) if rng.randrange(3)})
        if degree(p)>=1:return p


def closure(source):
    """Small controls only: exact trial factor and distinct ordinary supply."""
    def factor(n):
        out={};p=2
        while p*p<=n:
            while n%p==0:out[p]=out.get(p,0)+1;n//=p
            p+=1
        if n>1:out[n]=out.get(n,0)+1
        return out
    seen=set();todo=[]
    for p,k in factor(source).items():
        if p not in (2,5): assert k==1;todo.append(p)
    while todo:
        p=todo.pop();assert p not in seen;seen.add(p)
        for q,k in factor(p+1).items():
            if q not in (2,5): assert k==1;todo.append(q)
    return sorted(seen)


def prefix_cap(e,X,Y,D5):
    f=F(1);W=H=0;R=1;N=len(D5);prefixes=charges=0
    target=F(2**(Y+1),5**X)
    C=0
    while 5**(C+1)<=2*Y+3:C+=1
    assert N<=Y and target<2
    for j,p in enumerate(D5):
        z=X+W;g=target/f-1
        assert g>=F(1,5**z)
        assert p<=5**e
        assert g<=F(2*(Y+1),p)
        assert p<=2*(Y+1)*5**z
        t=vp(p+1,5);h=vp(p+1,2)
        assert t<=z+C
        if t: charges+=1
        W+=t;H+=h;f*=F(p+1,p);prefixes+=1
    assert H==Y and X+W==e
    assert f*(1+F(1,5**e))==target
    assert e<=2**charges*X+(2**charges-1)*C<=2**Y*(X+C)<5**X*(X+C)
    return prefixes,charges


def check_root_bound(P,X,a,e):
    Y,z,u,v=transfer(X,a,e);d=degree(P);h=height(P)
    coeff=defaultdict(int)
    for (i,j),c in P.items():coeff[i]+=c*v.numerator**j*v.denominator**(d-j)
    coeff=clean(coeff)
    assert univar(coeff,u)==0
    if not coeff: return False
    k=max(coeff);assert k>=1
    lead=coeff[k]
    assert lead%u.denominator==0
    assert u.denominator%2**(a-Y)==0
    assert abs(lead)<=(d+1)*h*(5**e+1)**d
    return True

counts=defaultdict(int)
for _ in range(900):
    P=randompoly(rng.randint(1,6));t=rng.randrange(4)
    for i in range(t):P=mul(P,{(1,1):1,(0,0):-1})
    X=rng.randint(1,140);Y=(5**X).bit_length()-1
    stripped,m=check_poly(P,X,Y+rng.randrange(90),X+rng.randrange(80))
    counts['polynomial_controls']+=1;counts['stripped_hyperbola_factors']+=stripped;counts['weighted_coordinates']+=m
for _ in range(360):
    X=rng.randint(1,180);Y=(5**X).bit_length()-1;a=Y+rng.randrange(100);e=X+rng.randrange(120)
    Y,z,u,v=transfer(X,a,e)
    P={(1,0):u.denominator,(0,0):-u.numerator}
    for _ in range(rng.randrange(3)):P=mul(P,{(1,1):1,(0,0):-1})
    t,m=check_poly(P,X,a,e);assert check_root_bound(P,X,a,e)
    counts['planted_nonvertical_relations']+=1;counts['stripped_hyperbola_factors']+=t;counts['weighted_coordinates']+=m
    P={(0,1):v.denominator,(0,0):-v.numerator}
    check_poly(P,X,a,e);assert not check_root_bound(P,X,a,e)
    counts['vertical_relations_recognized']+=1
# Fixed rational relations between monomials cannot cancel when the 5-valuations are separated.
for _ in range(1500):
    X=rng.randint(10,130);Y=(5**X).bit_length()-1;D=rng.randint(1,20)
    js=sorted(rng.sample(range(D+1),rng.randint(2,D+1)));cs=[rng.choice([-1,1])*rng.randrange(1,10**5) for j in js]
    bs=[rng.randrange(-1000,1001) for j in js];bs[-1]=rng.choice([-1,1])*rng.randrange(1,1001)
    vals=[b*c*2**(j*Y)*5**((D-j)*X) for b,c,j in zip(bs,cs,js) if b]
    assert vp(bs[-1]*cs[-1],5)<X
    assert sum(vals)!=0 and vp(sum(vals),5)==vp(vals[-1],5)
    counts['unique_minimum_valuation_controls']+=1
for a,e in [(2,1),(6,1),(18,4)]:
    D2=closure(2**a+1);D5=closure(5**e+1);assert not set(D2)&set(D5)
    X=vp(2**a+1,5)+sum(vp(p+1,5) for p in D2);Y=sum(vp(p+1,2) for p in D5)
    assert sum(vp(p+1,2) for p in D2+D5)==a
    assert X+sum(vp(p+1,5) for p in D5)==e
    assert transfer(X,a,e)[0]==Y
    assert prod(p+1 for p in D2+D5)*(2**a+1)*(5**e+1)==2**(a+1)*5**e*prod(D2+D5)
    n,m=prefix_cap(e,X,Y,D5);counts['known_balance_controls']+=1;counts['charged_prefixes']+=n;counts['positive_charge_vertices']+=m
print(json.dumps(dict(sorted(counts.items())),indent=2))
