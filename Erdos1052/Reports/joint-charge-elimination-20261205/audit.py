#!/usr/bin/env python3
"""Exact regression for reciprocal elimination and slow-coefficient arithmetic.
Finite controls only. No claim that a synthetic tree is an H2 solution.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm, prod
import json
import random
import sympy as sp

rng = random.Random(10521205)
x, z = sp.symbols('x z')
C = Counter()

def qfloor(A, B):
    """floor(A+B sqrt(2)), exactly, for rational A,B."""
    A, B = F(A), F(B)
    d = lcm(A.denominator, B.denominator)
    a, b = int(A*d), int(B*d)
    k = isqrt(2*b*b)
    if b < 0:
        k = -k-1
    return (a+k)//d

def qnonnegative(A,B):
    A,B=F(A),F(B)
    if not B: return A >= 0
    if not A: return B > 0
    if A > 0 and B > 0: return True
    if A < 0 and B < 0: return False
    return A*A >= 2*B*B if A > 0 else 2*B*B >= A*A

profiles=[([(F(0),F(1,4)),(F(1,2),-F(1,4)),(F(0),F(0))],F(7,5)),
          ([(F(0),F(1,8)),(F(1,4),-F(1,8)),(F(0),F(1,8))],F(7,5)),
          ([(F(1,2),-F(1,4)),(F(1,4),-F(1,8))],F(10,7))]
for ab,r in profiles:
    c=[a+b*r for a,b in ab]
    assert all(v>=0 for v in c)
    assert qnonnegative(sum(a for a,b in ab)-sum(c),sum(b for a,b in ab))
    q=lcm(*(v.denominator for v in c),*(b.denominator for a,b in ab))
    j=[int(q*v) for v in c]; d=[int(q*b) for a,b in ab]
    for n in range(1,1001):
        t0=n//q; t1=qfloor(-r*n/q,F(n,q))
        hs=[qfloor(a*n,b*n) for a,b in ab]
        for h,jj,dd in zip(hs,j,d):
            s=h-jj*t0-dd*t1
            assert h==jj*t0+dd*t1+s
            assert abs(s)<=1+jj+abs(dd)
            assert h>=0
            C['basis_coordinates']+=1
        C['basis_profiles']+=1
        if t1<0: C['negative_independent_coordinates']+=1

# A sparse polynomial dictionary with exact rational coefficients, independent
# of SymPy's Laurent manipulation, for joint marks at synthetic integer nodes.
def pmul(A,B):
    R={}
    for u,a in A.items():
        for v,b in B.items():
            k=tuple(i+j for i,j in zip(u,v)); R[k]=R.get(k,F(0))+a*b
    return {k:v for k,v in R.items() if v}
def peval(A,values):
    return sum((a*prod(v**k for v,k in zip(values,u)) for u,a in A.items()),F(0))
zero=(0,0,0)
for run in range(360):
    beta,gamma=(2,5) if run%2==0 else (5,2)
    N=rng.randrange(1,13); K=rng.randrange(min(5,N)+1)
    marked=set(rng.sample(range(N),K)); ch=[[] for _ in range(N)]
    for i in range(1,N): ch[rng.randrange(i)].append(i)
    t0=rng.randrange(1,10); t1=rng.randrange(-3,4); t2=rng.randrange(-3,4)
    A={}; vals={}; den=1; U=1
    for i in reversed(range(N)):
        h=rng.randrange(1,12); w=rng.randrange(0,7)
        if i in marked:
            j=rng.randrange(4); b=rng.randrange(-2,3); d=rng.randrange(-2,3)
            s=h-j*t0-b*t1; r=w-d*t2
            coef=F(beta)**s*F(gamma)**r
            den*=beta**max(0,-s)*gamma**max(0,-r)
            U*=beta**max(0,s)*gamma**max(0,r)
            M={(j,b,d):coef}
            assert peval(M,[F(beta)**t0,F(beta)**t1,F(gamma)**t2])==beta**h*gamma**w
        else:
            M={zero:F(beta**h*gamma**w)}; U*=beta**h*gamma**w
        for child in ch[i]: M=pmul(M,A[child])
        M[zero]=M.get(zero,F(0))-1
        A[i]={u:a for u,a in M.items() if a}
        vals[i]=beta**h*gamma**w*prod(vals[c] for c in ch[i])-1
    assert peval(A[0],[F(beta)**t0,F(beta)**t1,F(gamma)**t2])==vals[0]
    assert len(A[0])<=2**K
    assert all(u[0]>=0 for u in A[0])
    assert all((den*v).denominator==1 for v in A[0].values())
    assert sum(abs(den*v) for v in A[0].values())<=2**N*den*U
    C['synthetic_trees']+=1; C['synthetic_nodes']+=N
    C['support_and_height_checks']+=1

# Real local prime trees, with exact factorization and uniqueness; these
# need not extend to an exact global solution. Include all known E controls.
def ordinary_tree(p):
    seen=set()
    def go(r):
        if r in seen: raise ValueError('collision')
        seen.add(r); f=sp.factorint(r+1)
        if any(v!=1 for s,v in f.items() if s not in (2,5)):
            raise ValueError('ordinary square')
        h=int(f.get(2,0)); w=int(f.get(5,0))
        return (int(r),h,w,[go(int(s)) for s in sorted(f) if s not in (2,5)])
    try: tree=go(p)
    except ValueError: return None
    if prod(F(r+1,r) for r in seen)>=2: return None
    return tree

def flatten(T):
    return [T]+[v for c in T[3] for v in flatten(c)]

def bareiss_det(A):
    A=[list(map(int,r)) for r in A]; n=len(A); sign=1; old=1
    if n==0:return 1
    for k in range(n-1):
        if not A[k][k]:
            i=next((i for i in range(k+1,n) if A[i][k]),None)
            if i is None:return 0
            A[k],A[i]=A[i],A[k];sign=-sign
        p=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v=A[i][j]*p-A[i][k]*A[k][j]
                assert v%old==0
                A[i][j]=v//old
        for i in range(k+1,n): A[i][k]=0
        old=p
    return sign*A[-1][-1]

def sylvester_abs(A,B):
    u=list(map(int,A.all_coeffs()));v=list(map(int,B.all_coeffs()))
    m=len(u)-1;n=len(v)-1
    M=[[0]*i+u+[0]*(n-1-i) for i in range(n)]
    M += [[0]*i+v+[0]*(m-1-i) for i in range(m)]
    return abs(bareiss_det(M))

fixtures=[]
for beta,nmax in [(2,24),(5,15)]:
    for n in range(1,nmax+1):
        for p in sp.factorint(beta**n+1):
            if p in (2,5): continue
            T=ordinary_tree(int(p))
            if T is not None: fixtures.append((beta,n,int(p),T))
# The exact E controls and their complete source forests.
for a,e,P in [(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]:
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    seen=set()
    for beta,n in [(2,a),(5,e)]:
        for p in sp.factorint(beta**n+1):
            if p in (2,5):continue
            T=ordinary_tree(int(p)); assert T is not None
            ids={v[0] for v in flatten(T)}
            assert not seen&ids; seen |= ids
            if not any((b,m,r)==(beta,n,int(p)) for b,m,r,t in fixtures): fixtures.append((beta,n,int(p),T))
    assert seen==set(P)
    C['exact_E_controls']+=1

zero_examples=[]
for beta,n,p,T in fixtures:
    nodes=flatten(T); C['local_prime_trees']+=1
    for q in range(1,7):
        t,r=divmod(n,q); A=sp.Poly(z**q+beta**n,z)
        fac=[U for U,mult in sp.factor_list(A)[1] if int(U.eval(1))%p==0]
        assert fac
        for U in fac:
            D=U.degree()
            V=sp.Poly(sp.cancel(x**D*U.as_expr().subs(z,F(beta**t,1)/x)),x,domain=sp.ZZ).primitive()[1]
            if V.LC()<0: V=-V
            F0=sp.Poly(beta**r*x**q+1,x,domain=sp.QQ)
            assert F0.rem(V).is_zero
            assert int(V.eval(beta**t))%p==0
            C['reciprocal_factor_checks']+=1
            marks_list=[[0]*len(nodes), [rng.randrange(3) for _ in nodes], [rng.randrange(4) for _ in nodes]]
            if beta==2 and n==6 and p==13 and q==4:
                marks_list += list(product(range(5),repeat=len(nodes)))
            for marks in marks_list:
                jj={v[0]:j for v,j in zip(nodes,marks)}; J=sum(marks)
                def LP(v):
                    return beta**(v[1] if beta==2 else v[2])*(7-beta)**(v[2] if beta==2 else v[1])*z**(-jj[v[0]])*prod(LP(c) for c in v[3])-1
                L=sp.expand(LP(T))
                PP=sp.Poly(sp.expand(z**J*L),z,domain=sp.ZZ)
                G=sp.Poly(sp.expand(L.subs(z,sp.Rational(beta**t,1)/x)),x,domain=sp.QQ)
                assert PP.eval(1)==p and G.eval(beta**t)==p
                R1=U.resultant(PP); R2=V.resultant(G)
                assert (R1==0)==(R2==0)
                # Independent fraction-free determinant on the cleared integer polynomials.
                den,Gint=G.clear_denoms(convert=True)
                Rint=V.resultant(Gint)
                assert abs(int(Rint))==sylvester_abs(V,Gint)
                assert R2*den**D==Rint
                C['exact_resultant_checks']+=1
                C['independent_Bareiss_checks']+=1
                if int(U.eval(1))>p or J<=D:
                    assert R1!=0
                    C['guaranteed_nonzero']+=1
                    if J==D:C['degree_equality_cases']+=1
                if R2:
                    assert int(sp.numer(R2))%p==0 and int(sp.denom(R2))%p!=0
                    C['nonzero_prime_divisibility']+=1
                else:
                    assert int(U.eval(1))==p and J>D
                    C['zero_outside_guarantee']+=1
                    if len(zero_examples)<10:zero_examples.append([beta,n,p,q,list(marks),D])

# Integer helper: a positive scaled integer gap implies strict degree separation.
for _ in range(20000):
    n=rng.randrange(1,200);D=rng.randrange(20);J=rng.randrange(20);q=rng.randrange(1,20)
    H=rng.randrange(500);r=rng.randrange(n);s=rng.randrange(n)
    if n*J<=q*H+r and q*H<=n*D+s and r+s<n:
        assert J<=D;C['degree_gap_premises']+=1
    C['degree_gap_controls']+=1

print(json.dumps({'counts':dict(sorted(C.items())), 'zero_examples':zero_examples},sort_keys=True,indent=2))
