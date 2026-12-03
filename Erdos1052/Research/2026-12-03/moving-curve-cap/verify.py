#!/usr/bin/env python3
"""Independent exact controls using polynomial division, not audit.py's diagonal method."""
import json, random
from collections import Counter
from fractions import Fraction as F
from math import comb, gcd, lcm, prod, isqrt
import sympy as s
rng=random.Random(319051)
u,v=s.symbols('u v'); hyper=s.Poly(u*v-1,u,v,domain=s.ZZ)
counts=Counter()

def h(p):return max(abs(int(c)) for c in p.coeffs())
def ord5(n):
    n=abs(n);assert n>0
    k=0
    while n%5==0:k+=1;n//=5
    return k

def ord2(n):return (abs(n)&-abs(n)).bit_length()-1

def normprod(w):
    return F(abs(sum(w))*prod(abs(t) for t in w[1:]),prod(2**ord2(t)*5**ord5(t) for t in w))

def T(X,aoff,eoff):
    q=5**X;Y=q.bit_length()-1;a=Y+aoff;e=X+eoff
    z=F(2**Y,q);U=F(2**a+1,2**aoff*q);V=F(5**e+1,2**Y*5**eoff)
    assert U*V==(1+F(1,2**a))*(1+F(1,5**e))
    return Y,a,e,z,U,V

def peval(P,x,y):
    return sum((int(c)*x**i*y**j for (i,j),c in P.terms()),F(0))

def verify(P,X,aoff,eoff):
    d=P.total_degree();H=h(P);Q=P;t=0
    while True:
        div,rem=Q.div(hyper)
        if not rem.is_zero:break
        Q=div;t+=1
    assert Q*hyper**t==P and h(Q)<=(d+1)**t*H
    Y,a,e,z,U,V=T(X,aoff,eoff)
    # Independently build the univariate polynomial with SymPy expansion.
    Z=s.Symbol('Z');R=s.Poly(s.expand(sum(c*Z**(d+i-j) for (i,j),c in Q.terms())),Z,domain=s.ZZ)
    assert not R.is_zero and R.degree()<=2*d
    co={j:int(c) for (j,),c in R.terms()}
    r=F(int(R.eval(s.Rational(z.numerator,z.denominator)).p),int(R.eval(s.Rational(z.numerator,z.denominator)).q))
    assert abs(r-z**d*peval(Q,U,V))<=F(2*comb(d+2,2)*d*3**(d-1)*h(Q),5**X)
    w=[co[j]*2**(j*Y)*5**((2*d-j)*X) for j in sorted(co)]
    assert sum(w)==r*5**(2*d*X)
    assert normprod(w)<=2**(2*d)*abs(r)*max(map(abs,co.values()))**(len(w)-1)
    g=gcd(*w);assert normprod([t//g for t in w])<=normprod(w)
    counts['polynomial_divisions']+=1;counts['removed_factors']+=t;counts['weighted_coordinates']+=len(w)
    if peval(P,U,V)==0:
        const=V.denominator**d
        px=s.Poly(s.expand(P.as_expr().subs(v,s.Rational(V.numerator,V.denominator))*const),u,domain=s.ZZ)
        if px.is_zero:counts['vertical_relations']+=1
        else:
            lead=int(px.LC());assert lead%U.denominator==0
            assert abs(lead)<=(d+1)*H*(5**e+1)**d
            counts['rational_root_checks']+=1

for _ in range(240):
    d=rng.randint(1,5)
    P=s.Poly(sum(rng.randint(-50,50)*u**i*v**j for i in range(d+1) for j in range(d+1-i)),u,v,domain=s.ZZ)
    if P.total_degree()==0:P+=s.Poly(u,u,v)
    P*=hyper**rng.randrange(3)
    verify(P,rng.randint(1,70),rng.randrange(50),rng.randrange(50))
for _ in range(120):
    X=rng.randint(1,85);ao=rng.randrange(60);eo=rng.randrange(60);_,_,_,_,U,V=T(X,ao,eo)
    # Mixed nonvertical linear relation; no sharing code with generator.
    g=lcm(U.denominator,V.denominator)
    P=s.Poly(g*u+g*v-int(g*(U+V)),u,v,domain=s.ZZ)*hyper**rng.randrange(3)
    verify(P,X,ao,eo)
    P=s.Poly(V.denominator*v-V.numerator,u,v,domain=s.ZZ)
    verify(P,X,ao,eo)

# Finite regression for linear relations of height <= floor(5^(X/4)).
# Solve the congruence in b for each c, independently cross-check small rows by direct enumeration.
def ceildiv(n,d):return -((-n)//d)
def linear_count(U,V,H):
    L=lcm(U.denominator,V.denominator);A=int(U*L);B=int(V*L)
    g=gcd(A,L);mod=L//g;inv=pow(A//g,-1,mod) if mod>1 else 0
    ct=0
    for c in range(-H,H+1):
        if B*c%g:continue
        b0=(-B*c//g*inv)%mod if mod>1 else 0
        lo=max(-H,ceildiv(-L*H-B*c,A));hi=min(H,(L*H-B*c)//A)
        ct+=max(0,(hi-b0)//mod-ceildiv(lo-b0,mod)+1)
    return ct-1 # zero triple
linear_examples=[]
for X in range(1,17):
    H=isqrt(isqrt(5**X))
    for ao in (0,1,5):
        for eo in (0,1,5):
            _,_,_,_,U,V=T(X,ao,eo);ct=linear_count(U,V,H)
            assert ct>=0
            counts['linear_congruence_rows']+=1
            if ct:linear_examples.append([X,ao,eo,H,ct])
            if X<=6:
                brute=sum(1 for b in range(-H,H+1) for c in range(-H,H+1) if (b or c) and (b*U+c*V).denominator==1 and abs(b*U+c*V)<=H)
                assert ct==brute;counts['linear_bruteforce_rows']+=1
# Real small five-source closures, allowing only ordinary squarefree supply; test exact necessary range.
valid=[]
for e in range(1,16):
    queue=[];seen=set();bad=False
    factors=s.factorint(5**e+1)
    for p,k in factors.items():
        if p not in (2,5):
            if k!=1:bad=True
            queue.append(int(p))
    while queue and not bad:
        p=queue.pop()
        if p in seen:bad=True;break
        seen.add(p)
        for q,k in s.factorint(p+1).items():
            if q not in (2,5):
                if k!=1:bad=True
                queue.append(int(q))
    if bad:continue
    Y=sum(ord2(p+1) for p in seen);X=e-sum(ord5(p+1) for p in seen)
    if X<1 or Y!=(5**X).bit_length()-1:continue
    F5=prod(F(p+1,p) for p in seen);T5=F(2**(Y+1),5**X);assert T5==F5*(1+F(1,5**e))
    c=0
    while 5**(c+1)<=2*Y+3:c+=1
    assert e<5**X*(X+c)
    valid.append([e,X,Y,len(seen)])
    f=F(1);w=0
    for p in sorted(seen):
        z=X+w
        assert F(1,5**z)<=T5/f-1<=F(2*(Y+1),p)
        assert ord5(p+1)<=z+c
        f*=F(p+1,p);w+=ord5(p+1);counts['five_prefix_controls']+=1
print(json.dumps({'counts':dict(sorted(counts.items())), 'linear_nonzero_rows':linear_examples,'valid_small_five_sources':valid},indent=2))
