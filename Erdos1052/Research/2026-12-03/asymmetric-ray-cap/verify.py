#!/usr/bin/env python3
"""Independent standard-library controls: suffix products, cross multiplication,
coefficient convolution, determinant by rational elimination, AM-GM via smoothing.
Only arithmetic is verified here; Ridout/Subspace/ESS are external theorems.
"""
from fractions import Fraction as F
from itertools import product
from math import prod,lcm
import random,json
rng=random.Random(202612030907)
counts={}
def add(key,n=1): counts[key]=counts.get(key,0)+n

def det(M):
    A=[[F(v) for v in row] for row in M]; d=F(1); n=len(A)
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None:return F(0)
        if j!=i:A[i],A[j]=A[j],A[i];d=-d
        p=A[i][i];d*=p
        for j in range(i+1,n):
            q=A[j][i]/p
            for k in range(i+1,n):A[j][k]-=q*A[i][k]
            A[j][i]=0
    return d

def conv(a,b):
    ans=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):ans[i+j]+=x*y
    return ans

def peval(a,t):
    ans=0
    for c in reversed(a):ans=ans*t+c
    return ans

def resultant_at(f,g):
    fc=f[::-1];gc=g[::-1];r=len(fc)-1;s=len(gc)-1
    return det([[0]*i+fc+[0]*(s-1-i) for i in range(s)]+[[0]*i+gc+[0]*(r-1-i) for i in range(r)])

report=json.load(open('verification.json'))
for case in report['resultants']:
    r=case['r'];s=case['s'];cs=case['cs'];A=case['A'];D=case['D']
    polys=case['polys']; f=[case['C2']];g=[case['C5']]
    for i,row in enumerate(polys):
        v=[cs[i]-row[0]]+[-v for v in row[1:]]
        if i<r:f=conv(f,v)
        else:g=conv(g,v)
    terms=case['terms']; assert len({tuple(t[0]) for t in terms})==len(terms)
    assert any(i2==0 and i5==0 and coef for (iz,i2,i5),coef in terms)
    nr,ns=len(f)-1,len(g)-1
    lead=[(tuple(e),c) for e,c in terms if e[2]==nr]
    assert lead==[((nr,0,nr),f[-1]**ns*(-1)**nr)]
    add('resultant_leading_checks',2)
    def check(z,u,v):
        fc=f[:];fc[0]-=A*z+u
        gc=[z*x for x in g];gc[0]-=z*v+D
        val=resultant_at(fc,gc)
        expected=sum(c*z**i*u**j*v**k for (i,j,k),c in terms)
        assert val==expected
        add('determinant_evaluations')
        return val
    for j in range(30):check(rng.randint(1,15),rng.randint(-20,20),rng.randint(-20,20))
    for j in range(20):
        z=F(rng.randint(1,10),rng.randint(1,10));t=F(rng.randint(-5,5),rng.randint(1,7))
        u=peval(f,t)-A*z;v=peval(g,t)-D/z
        assert check(z,u,v)==0
        add('planted_common_roots')

for trial in range(450):
    k=rng.randint(2,8); r=rng.randrange(1,k); bs=[];ps=[];hs=[];ts=[]
    for i in range(k):
        c=11+2*i
        h=[rng.randint(1,10) for _ in range(rng.randint(1,10))]
        t=[rng.randint(0,5) for _ in h];M=[2**j*5**l for j,l in zip(h,t)]
        B=prod(M);E=sum(prod(M[j+1:]) for j in range(len(M)))
        p=c
        for m in M:p=m*p-1
        assert B*c-p==E and 0<=E<B
        bs.append(B);ps.append(p);hs.append(sum(h));ts.append(sum(t))
        add('suffix_expansions')
    B=lcm(*bs);scaled=[p*(B//b) for p,b in zip(ps,bs)]
    assert all(x*b==p*B for x,p,b in zip(scaled,ps,bs))
    # cross-check the two independent source scaling factors by integer products
    P2,P5=prod(bs[:r]),prod(bs[r:]); h2,h5=sum(hs[:r]),sum(hs[r:]);t2,t5=sum(ts[:r]),sum(ts[r:])
    a0,e0=3,2;a=a0+h2+h5;e=e0+t2+t5
    Z=F(2**h5,5**t2)
    assert F(2**a+1,P2)==2**a0*Z+F(1,P2)
    assert F(5**e+1,P5)==5**e0/Z+F(1,P5)
    assert F((2**a+1)*(5**e+1),P2*P5)==2**a0*5**e0*(1+F(1,2**a))*(1+F(1,5**e))
    add('source_cross_multiplications',3)

# Check the exact Taylor remainder using the elementary symmetric sum directly.
for k in range(2,8):
    for n in range(150):
        u=[F(rng.randint(-9,9),10) for _ in range(k)]
        eps=max(map(abs,u));lhs=prod((1-x for x in u),start=F(1))
        coeff=[F(1)]
        for x in u:coeff=conv(coeff,[1,-x])
        assert sum(coeff)==lhs and coeff[1]==-sum(u)
        assert abs(sum(coeff[2:]))<=2**k*eps**2
        add('independent_expansions')
        # AM-GM check via direct pair replacement, preserving total sum.
        w=[F(rng.randint(90,110),100) for _ in range(k-1)]
        w.append(k-sum(w));assert min(w)>0
        assert prod(w)<=1
        add('positive_stationary_products')
for k in range(2,31):
    for j in range(0,31):
        eta=F(j,31*(k+1));g=1-(k+1)*eta;A=1+(k-1)*eta;eps=g/(2*A)
        # avoid division and check the strict exponent margin by cross-multiplication
        assert 2*(1-eta)>A*(1+eps)
        assert 2*(1-eta)> (1-eta)*(1+eps)
        add('independent_exponent_margins')
print(json.dumps({'counts':counts,'status':'INDEPENDENT_ARITHMETIC_CONTROLS_OK'},sort_keys=True,indent=2))
