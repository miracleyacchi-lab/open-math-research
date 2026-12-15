"""Exact algebra/packet controls; repeated ordinary labels may occur, no UPN existence claim."""
import sympy as sp
from collections import Counter
from math import prod
from fractions import Fraction
C=Counter();z=sp.Symbol('z')
def poly(f):
    return {i[0]:int(c) for i,c in sp.Poly(f,z).terms()}
def mul(a,b):
    c={}
    for i,v in a.items():
        for j,w in b.items():c[i+j]=c.get(i+j,0)+v*w
    return {i:v for i,v in c.items() if v}
def sub(a,b):
    a=dict(a)
    for i,v in b.items():a[i]=a.get(i,0)-v
    return {i:v for i,v in a.items() if v}
def stretch(a,k):return {i*k:v for i,v in a.items()}
def norm(a):return sum(map(abs,a.values()))
def value(a):return sum(v*5**i for i,v in a.items())
def div5(u):
    r={};last=0
    for i in range(max(u),0,-1):
        last=u.get(i,0)+5*last
        if last:r[i-1]=last
    assert u.get(0,0)+5*last==0
    assert sub(mul(r,{1:1}),mul(r,{0:5}))==u
    return r
def carry(A,B,P,L,D):
    U=sub(mul(A,P),B);R=div5(U)
    assert all(R.get(i,0)%2 for i in range(D-L,D))
    s=0;runs=[]
    for i in range(D-L,D):
        if i==D-L or U.get(i,0):runs.append(1)
        else:
            assert R[i-1]==5*R[i];runs[-1]+=1
    s=len(runs)
    assert s<=len(U)+1
    assert sum(5**l-1 for l in runs)<=4*norm(R)<=norm(U)
    # Integer AM-GM inequality verifies (2) exactly.
    assert 5**L*s**s<=(s+norm(U))**s
    C['protected high intervals']+=1
def root_tree(p):
    f=sp.factorint(p+1);h=int(f.get(2,0));w=int(f.get(5,0));P={w:2**h};H=h
    for q,k in f.items():
        if q in (2,5):continue
        for _ in range(k):
            A,a=root_tree(int(q));P=mul(P,A);H+=a
    return sub(P,{0:1}),H
def forest(Q):
    P={0:1};H=0
    for p,k in sp.factorint(Q).items():
        assert p not in (2,5)
        for _ in range(k):
            A,a=root_tree(int(p));P=mul(P,A);H+=a
    assert value(P)==Q and P.get(0,0)%2 and all(v%2==0 for i,v in P.items() if i)
    assert norm(P)<=3**H and len(P)<=2**H
    return P,H
# Polynomial identities and interval parity, without factoring large integer packets.
for r in (1,3,5,7,9,15,21,25,35,45):
    f=int(sp.totient(r));F=poly(sp.cyclotomic_poly(2*r,z))
    assert norm(F)<=2**f and len(F)<=f+1
    for q in (3,5,7,11):
        if r%q==0:continue
        for j in (1,2):
            A=stretch(F,4*q**(j-1));B=stretch(F,4*q**j)
            L=4*(q-1)*q**(j-1);D=4*q**j*f
            U=sub(A,B)
            assert U[D]==-1 and all(U.get(i,0)==0 for i in range(D-L+1,D))
            # exact identity at 5 using sparse Horner arithmetic, no source factorization.
            Q=poly(sp.cyclotomic_poly(2*r*q**j,z))
            assert mul(stretch(Q,4),A)==B
            C['lattice polynomial identities']+=1
            if D<=56:
                P,H=forest(value(stretch(Q,4)))
                carry(A,B,P,L,D)
                assert q**j<=2*(f+1)*2**H*(H+f+1)
                C['factored lattice packet controls']+=1
for m,q in ((4,3),(4,5),(4,7),(4,11),(12,3),(12,5),(20,3)):
    M=m*q
    # Restrict to moderate factorization sizes.
    if M>48:continue
    V=(5**M+1)//(5**m+1);assert V*(5**m+1)==5**M+1
    P,H=forest(V)
    carry({0:1,m:1},{0:1,M:1},P,M-m,M)
    assert M<=6*2**H*(H+2)
    C['factored chain packet controls']+=1
for k in C:print(k,C[k])
assert C['factored lattice packet controls'] and C['factored chain packet controls']
print('PASS: lattice/chain arithmetic controls; not an absolute X bound')
