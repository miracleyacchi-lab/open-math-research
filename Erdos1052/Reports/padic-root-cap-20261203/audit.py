#!/usr/bin/env python3
"""Exact arithmetic regression for the two-place root bound, not a proof of Yu/Matveev."""
from fractions import Fraction as F
from math import prod, isqrt
import json


def factor(n):
    out={}; p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1; n//=p
        p=3 if p==2 else p+2
    if n>1: out[n]=out.get(n,0)+1
    return out


def vp(n,q):
    assert n>0
    k=0
    while n%q==0: n//=q; k+=1
    return k


def order(a,p):
    n=p-1
    for q in factor(n):
        while n%q==0 and pow(a,n//q,p)==1: n//=q
    assert pow(a,n,p)==1
    return n


def C(q,K): return 10**13*q*(2+K.bit_length())

def D(q,K,T): return 10**14*(2+K.bit_length())*(1+T+q.bit_length())

def R(q,K,T): return 4*C(q,K)*(2*C(q,K)*D(q,K,T)).bit_length()

# Safe integer majorants for the two cited constants. For Yu n<=2,
# exp(1)<3, 2^(5/2)<8, ln4<2, ln2<1, lnq>1/2,
# height factors <=2 and L. For Matveev n<=3, 3^4.5<3^5.
yu=48**6*8*2*4*2
matveev=14*30**6*3**5*2//10
assert yu<10**13 and matveev<10**12

# Check uniform endpoint domination via exact integer powers for the bitlength
# parameter. The actual upper bound proof uses e^x/x increasing for x>=1.
for l in range(1,2049):
    assert 2**(4*l)>4*l*2**(l-1)

# Exact root packet examples with small quotients. Exclude cases where an
# ordinary square or a nonprimitive ordinary factor breaks the hypotheses.
# These are packets, not full unitary-perfect balances or H2 solutions.
packets=[]; rejected=[]; root_controls=0
specs=[]
for base in (2,5):
    for b in (1,2,4,8):
        for q in (3,5,7,11,13,17,19,23,29,31):
            d=q; m=1
            while b*d<=(34 if base==2 else 16):
                N=b*d; n0=N//q
                Q=(base**N+1)//(base**n0+1)
                assert Q*(base**n0+1)==base**N+1
                specs.append((base,b,q,m,N,n0,Q))
                m+=1; d*=q
# Base Fermat factor; q=2, b=1, m=t, n0=0 denotes no quotient.
for t in (2,3,4,5):
    N=2**t; specs.append((2,1,2,t,N,0,2**N+1))
for base,b,q,m,N,n0,Q in specs:
    fs=factor(Q); c=fs.pop(5,0) if base==2 else 0
    assert 2 not in fs and 5 not in fs
    if any(v!=1 or order(base,p)!=2*N for p,v in fs.items()):
        rejected.append([base,b,q,m,N,Q,'square or nonprimitive root']);continue
    roots=list(fs); H=W=0; J=1; Fr=F(1)
    for p in roots:
        h=vp(p+1,2); w=vp(p+1,5); j=(p+1)//(2**h*5**w)
        assert j%2 and j%5 and (p-1)%(2*N)==0
        if base==2:
            assert h<=2
            A=2**(h-1)*j; z=w; beta=5
        elif w:
            assert h==1
            A=j; z=w; beta=5
        else:
            A=j; z=h-1; beta=2
        assert A*beta**z-1==(p-1)//2>0
        assert vp(A*beta**z-1,q)>=m
        assert A<=2*j
        H+=h; W+=w; J*=j; Fr*=F(p+1,p); root_controls+=1
    if Fr>=2:
        rejected.append([base,b,q,m,N,Q,'root abundance >=2']);continue
    degree=N-n0
    rho=F(Q,base**degree)
    if n0:
        assert rho==F(1,1)+(-F(1,base**n0)+F(1,base**N))/(1+F(1,base**n0))
        assert 0<1-rho<F(1,base**n0)
    else:
        assert rho==1+F(1,2**N)
    value=F(2**H*5**(W+c)*J,base**degree)
    assert value==rho*Fr and value!=1
    assert len(roots)<N and H<4*N and W+c<4*N
    assert R(q,J,0 if n0==0 else b.bit_length()-1)>m
    packets.append(dict(base=base,b=b,q=q,m=m,N=N,degree=degree,Q=Q,source_five=c,roots=roots,H=H,W=W,J=J,rho=str(rho),value=str(value)))

# Direct finite controls of small-z case of the local Yu corollary.
small=0
for A in range(1,201):
    for beta in (2,5):
        for z in range(3):
            n=A*beta**z-1
            if not n:continue
            for q,m in factor(n).items():
                K=(A+1)//2
                assert m<=6+K.bit_length() and m<C(q,K)
                small+=1

examples=[]
for K in (1,10,50000,10**6,10**12):
    T=R(2,K,0)
    examples.append(dict(K=K,T=T,q43_odd_e_R=R(43,K,0),q43_binary_R=R(43,K,T)))
print(json.dumps(dict(yu_integer_majorant=yu,matveev_integer_majorant=matveev,endpoint_controls=2048,small_z_controls=small,packet_root_controls=root_controls,packets=packets,rejected=rejected,examples=examples),sort_keys=True,indent=2))
