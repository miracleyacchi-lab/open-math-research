#!/usr/bin/env python3
"""Exact independent controls of rational multiaffine compression.
Synthetic forests & implanted source identities, NOT actual H2 solutions."""
from fractions import Fraction as F
from math import gcd,lcm,prod,isqrt
from random import Random

rng=Random(10521215)

# A row/tree node is (tag, data, children). Repeated block data includes a unique variable.
def word(ms):
    M=1;V=0
    for m in ms:M*=m;V=m*V+1
    assert 0<V<=M-1
    return M,V

def add(p,q):
    out=dict(p)
    for i,c in q.items():out[i]=out.get(i,F(0))+c
    return {i:c for i,c in out.items() if c}

def mul(p,q):
    r={}
    for i,a in p.items():
        for j,b in q.items():
            assert i&j==0
            r[i|j]=r.get(i|j,F(0))+a*b
    return {i:c for i,c in r.items() if c}

def scale(p,c):return {i:v*c for i,v in p.items() if v*c}

def exact_poly(node):
    tag,data,ch=node
    if tag=='core':
        p={0:F(1)}
        for x in ch:p=mul(p,exact_poly(x))
        return add(scale(p,data),{0:F(-1)})
    ms,k,j=data
    M,V=word(ms);p=exact_poly(ch[0])
    if tag=='single':return add(scale(p,M),{0:F(-V)})
    f=F(V,M-1)
    return add(mul({1<<j:F(1)},p),{1<<j:-f,0:f})

def direct(node):
    tag,data,ch=node
    if tag=='core':return data*prod(map(direct,ch))-1
    ms,k,j=data
    q=direct(ch[0])
    for m in ms*k:q=m*q-1
    return q

def stats(node):
    # returns (D0,D,Q,num repeats)
    r=0;d0=1;d=1
    while node[0]!='core':
        tag,(ms,k,j),ch=node;M,V=word(ms)
        d*=M**k
        if tag=='single':d0*=M
        else:r+=1
        node=ch[0]
    _,m,ch=node
    sub=[stats(c) for c in ch]
    D0=m*prod(x[0] for x in sub)
    D=m*prod(x[1] for x in sub);Q=(2+r)*prod(x[2] for x in sub)
    return d0*D0,d*D,Q,r+sum(x[3] for x in sub)

def anti(node):
    tag,data,ch=node
    if tag=='core':
        G=prod(anti(c)[0] for c in ch)
        L=[1]
        for c in ch:L=[a*b for a in L for b in anti(c)[1]]
        return G,L
    G,L=anti(ch[0]);ms,k,j=data
    if tag=='single':return G,L
    M,V=word(ms);B=(M-1)//gcd(M-1,V)
    return lcm(G,B),L+[B]

def all_den(node):
    tag,data,ch=node
    if tag=='core':return prod(all_den(c) for c in ch)
    ms,k,j=data;M,V=word(ms)
    return all_den(ch[0])*((M-1)//gcd(M-1,V) if tag=='repeat' else 1)

def repeats(node):
    tag,data,ch=node
    if tag=='core':
        return {i:z for c in ch for i,z in repeats(c).items()}
    ms,k,j=data
    out=repeats(ch[0])
    if tag=='repeat':out[j]=prod(ms)**k
    return out

def gen(dep,state):
    m=rng.choice([2,4,8,10,20,50,100])
    ch=[gen(dep-1,state) for _ in range(rng.choice([0,1,2]))] if dep else []
    node=('core',m,ch)
    for _ in range(rng.randrange(4)):
        ms=tuple(rng.choice([2,8,32,10,50,20,4]) for _ in range(rng.randint(1,5)))
        k=rng.choice([1,1,2,3,4])
        j=state[0];state[0]+=1
        node=('single' if k==1 else 'repeat',(ms,k,j),[node])
    return node

forests=coeffs=ants=strict_lcm=even_admiss=even_inadmiss=0
for _ in range(1000):
    state=[0]
    fs=[gen(rng.randrange(3),state) for _ in range(rng.randint(1,2))]
    polys=[exact_poly(t) for t in fs]
    P={0:F(1)}
    for pp in polys:P=mul(P,pp)
    st=[stats(t) for t in fs]
    D0=prod(x[0] for x in st);D=prod(x[1] for x in st);Q=prod(x[2] for x in st)
    G=prod(anti(x)[0] for x in fs)
    aa=[1]
    for t in fs:aa=[u*v for u in aa for v in anti(t)[1]]
    assert G==lcm(*aa)
    assert G*G*D0<=D
    assert all((v*G).denominator==1 for v in P.values())
    assert sum(abs(v*G) for v in P.values())<=G*D0*Q
    Z={i:z for t in fs for i,z in repeats(t).items()}
    evalp=sum(v*prod(z for i,z in Z.items() if mask>>i&1) for mask,v in P.items())
    assert evalp==prod(map(direct,fs))
    strict_lcm+=G<prod(map(all_den,fs))
    coeffs+=len(P);ants+=len(aa);forests+=1

# Directly test cancellation for even words of rows ==-1 mod3.
for _ in range(5000):
    ms=[rng.choice([2,8,32,5**2*2,5**1*4,5**3*4]) for _ in range(2*rng.randint(1,4))]
    assert all(m%3==2 for m in ms)
    M,V=word(ms);B=(M-1)//gcd(M-1,V)
    assert M%3==1 and V%3==0
    if B%3:even_admiss+=1
    else:even_inadmiss+=1
print("forest controls",forests,"combined rational coefficients",coeffs,"explicit antichain products",ants,"strict reduced LCM",strict_lcm)
print("even template eligible",even_admiss,"even template ineligible",even_inadmiss)

# General source residue inequalities, exact integer test.
cuts=0
for b,d in [(2,3),(5,2)]:
    for _ in range(2000):
        n=rng.randint(3,100)
        if b==2:n|=1
        G=rng.randrange(1,b**(n//2)+1)
        if G%d==0:G+=1
        R=(b**n+1)//d
        assert d*R==b**n+1
        for i in range(1,n+1):
            p=b**i
            if p<2*G:continue
            r=(G*R)%p
            assert d*min(r,p-r)>=p-G
            assert 2*d*min(r,p-r)>=p
            cuts+=1
print("source residue cuts",cuts)

# Implant exact source identities with arbitrary multiaffine subset supports.
# This is independent of forest generation and directly tests the reflection argument.
profiles=gap_checks=local_mass=0
for b,d in [(2,3),(5,2)]:
    for _ in range(2200):
        H=sorted(rng.randrange(0 if b==5 else 1,21) for _ in range(rng.randrange(1,9)))
        T=sum(H)
        n=T+rng.randrange(1,15)
        if b==2:n|=1
        G=rng.randrange(1,b**min(n//2,12)+1)
        if G%d==0:G+=1
        R=(b**n+1)//d
        terms={}
        for j in range(rng.randrange(1,15)):
            mask=rng.randrange(1<<len(H))
            h=sum(x for l,x in enumerate(H) if mask>>l&1)
            terms[h]=terms.get(h,0)+rng.randint(-1000,1000)
        terms[0]=terms.get(0,0)+G*R-sum(c*b**h for h,c in terms.items())
        assert sum(c*b**h for h,c in terms.items())==G*R
        K=max(G,sum(abs(c) for c in terms.values()))
        s=0
        for h in H:
            if h>s:assert b**(h-s)<=2*d*K
            s+=h;gap_checks+=1
        for i in range(1,n+1):
            if b**i>=2*G:
                assert 2*d*sum(abs(c)*b**h for h,c in terms.items() if h<i)>=b**i
                local_mass+=1
        profiles+=1
print("implanted profiles",profiles,"reflected gap checks",gap_checks,"local mass checks",local_mass)

def prime(n):
    if n<2:return False
    return all(n%d for d in range(2,isqrt(n)+1))
seq=[811]
for m in [2,8,2,8]:seq.append(m*seq[-1]-1)
assert seq==[811,1621,12967,25933,207463] and all(map(prime,seq))
assert word([2,8])==(16,9) and (16-1)//gcd(9,15)==5
assert word([2,32])==(64,33) and 63//gcd(63,33)==21
print("local even-word prime path",seq)
print("PASS; synthetic controls are not H2 witnesses")
