#!/usr/bin/env python3
"""Exact arithmetic controls for matched-source pruning; no search claim for H2."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod, isqrt
import json

@lru_cache(None)
def factor(n):
    assert n>=1
    ans=[]; p=2
    while p*p<=n:
        if n%p==0:
            k=0
            while n%p==0: n//=p;k+=1
            ans.append((p,k))
        p=3 if p==2 else p+2
    if n>1: ans.append((n,1))
    return tuple(ans)

def vp(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k

def divs(n):
    out=[1]
    for p,k in factor(n):out=[x*p**i for x in out for i in range(k+1)]
    return sorted(out)

def odddivs(n):return [d for d in divs(n) if (n//d)%2]
def ell(x):return (5**x).bit_length()-1

def closure(N):
    f=dict(factor(N));s2=f.pop(2,0);s5=f.pop(5,0)
    if any(k!=1 for k in f.values()):return None
    work=list(f);seen=set();H=T=0
    while work:
        p=work.pop()
        if p in seen:return None
        seen.add(p);g=dict(factor(p+1));H+=g.pop(2,0);T+=g.pop(5,0)
        if any(k!=1 for k in g.values()):return None
        work.extend(g)
    P=prod((F(p+1,p) for p in seen),start=F(1))
    assert F(N)*P==2**(s2+H)*5**(s5+T)
    return frozenset(seen),H,T,s2,s5,P

@lru_cache(None)
def src(base,n):return closure(base**n+1)

def xy(base,n):
    S,H,T,w2,w5,P=src(base,n)
    if base==2:return w5+T,n-H
    return n-T,H

def pp(base,n):
    b=2**vp(n,2);u=n//b;qs={};parts={};seen=set()
    for d in divs(u):
        old=prod(qs[s] for s in qs if d%s==0);q,rem=divmod(base**(b*d)+1,old)
        assert rem==0 and q>1
        qs[d]=q;r=closure(q);assert r is not None and not seen.intersection(r[0])
        seen.update(r[0]);parts[d]=r
    assert seen==src(base,n)[0]
    return b,qs,parts

def phi(n):
    r=n
    for p,_ in factor(n):r=r//p*(p-1)
    return r

counts=dict(compatible_pairs=0,cut_pairs=0,binary_normalizations=0,five_normalizations=0,five_packet_weights=0,binary_packet_weights=0,strict_five_divisor_relations=0,odd_divisor_congruences=0)
solutions=set();cuts=set();proper=set();rows=[]
for a in range(1,37):
    A=src(2,a)
    if A is None:continue
    for e in range(1,17):
        if e%8==0:continue
        B=src(5,e)
        if B is None or A[0]&B[0] or A[5]*B[5]>=2:continue
        counts['compatible_pairs']+=1
        cs=odddivs(a);fs=odddivs(e);X2={};X5={}
        b,qs,parts=pp(2,a)
        for d,r in parts.items():
            counts['binary_packet_weights']+=1;assert r[2]+r[4]>=0
        for c in cs:
            r=src(2,c);assert r is not None and r[0]<=A[0]
            x,y=xy(2,c);X2[c]=x
            assert F(2**c+1,2**c)*r[5]==F(5)**x/F(2)**y
            if c==1:assert x==0 and y==-1
            else:assert x>=1 and y==ell(x)
            assert x==sum(t[2]+t[4] for d,t in parts.items() if c%(b*d)==0)
            counts['binary_normalizations']+=1
            if c%2:assert c%6==1;counts['odd_divisor_congruences']+=1
        b,qs,parts=pp(5,e);V={}
        for d,r in parts.items():
            V[d]=b*phi(d)-r[2];assert V[d]>=1
            counts['five_packet_weights']+=1
            if d>1:
                R=F(qs[d],5**(b*phi(d)))
                assert R<F(5**b-1,5**b-2)<=parts[1][5]
        for f in fs:
            r=src(5,f);assert r is not None and r[0]<=B[0]
            x,y=xy(5,f);X5[f]=x
            assert x>=1 and y==ell(x)
            assert F(5**f+1,5**f)*r[5]==F(2)**(y+1)/F(5)**x
            assert x==sum(t for d,t in V.items() if f%(b*d)==0)
            counts['five_normalizations']+=1
            if f%2:assert f%6==1;counts['odd_divisor_congruences']+=1
        for f in fs:
            for g in fs:
                if f<g and g%f==0:
                    assert X5[f]<X5[g];counts['strict_five_divisor_relations']+=1
        for c in cs:
            for f in fs:
                S=src(2,c)[0]|src(5,f)[0]
                n=2**c*5**f*prod(S);sigma=(2**c+1)*(5**f+1)*prod(p+1 for p in S)
                assert (sigma==2*n)==(X2[c]==X5[f]);counts['cut_pairs']+=1
                if sigma==2*n:
                    cuts.add((c,f,n))
                    if c==a and f==e:solutions.add((a,e,n))
                    else:proper.add((a,e,c,f,n))
        rows.append((a,e,sorted(X2.items()),sorted(X5.items())))

# Full-range weight lemma uses the algebraic inequality in README.md. These
# controls check the extremal V=0,H=1 case even without an actual forest.
ratio_controls=0
for b in (1,2,4):
    qs={}
    F0={1:F(4,3),2:F(16,13),4:F(320,313)}[b]
    for d in range(1,1000,2):
        old=prod(qs[s] for s in divs(d) if s!=d)
        q,r=divmod(5**(b*d)+1,old);assert r==0
        qs[d]=q
        if d==1:continue
        R=F(q,5**(b*phi(d)))
        assert 0<R<F(5**b-1,5**b-2)<=F0
        assert 2*F0/R>2
        ratio_controls+=1

# Purely scalar relaxation: not an ordinary-prime factorization or a solution.
# The base binary packet is 5; the base five packet is 6 with tree {3}.
def scalar(a,e,X):
    Y=ell(X);assert a>Y and e>X
    Q2=(2**a+1)//5;Q5=(5**e+1)//6
    assert Q2*5==2**a+1 and Q5*6==5**e+1
    F2=F(2**(a-Y)*5**(X-1),Q2)
    F5p=F(2**(Y-2)*5**(e-X),Q5)
    F5=F(4,3)*F5p
    assert F2>1 and F5p>1 and F2*F5<2
    assert F(2**a+1,2**a)*F(5**e+1,5**e)*F2*F5==2
    assert a%4==2 and e>=41 and e%6==1 and e%8!=0
    assert all(e%(2*d)!=d for d in (5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38))
    assert all(e%l for l in (11497,18013,11071))
    return (a,e,X,Y)

def prime(p):return factor(p)==((p,1),)
fixed=[scalar(2*p,43,38) for p in range(47,400) if prime(p)]
variable=[]
for X in range(21,301):
    if F(11,10)<F(5**X,2**ell(X))<F(6,5):
        p=ell(X)//2+1
        while not prime(p):p+=1
        q=max(42,X+1)
        while q%6!=1 or not prime(q):q+=1
        variable.append(scalar(2*p,q,X))
print(json.dumps(dict(status='MATCHED_TRANSFER_ARITHMETIC_CONTROLS_ACCEPTED',counts=counts,
                      exact_full_solutions=sorted(solutions),exact_distinct_matched_cuts=sorted(cuts),
                      proper_matched_cuts=sorted(proper),five_normalized_ratio_controls=ratio_controls,fixed_scalar_models=len(fixed),
                      variable_scalar_models=len(variable),scalar_example=fixed[0],
                      largest_scalar_example=variable[-1],rows=rows),sort_keys=True,indent=2))
