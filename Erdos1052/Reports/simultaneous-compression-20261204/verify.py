"""Exact regressions for simultaneous compression; no finite proof of H2 claimed."""
from fractions import Fraction as F
from random import Random
from math import prod
import json
import sympy as sp
rng=Random(105204)

def approximate(n,hs,Q):
    # Independent pigeonhole construction, using integer residue bins.
    bins={}
    for s in range(Q**len(hs)+1):
        key=tuple(Q*(s*h%n)//n for h in hs)
        if key in bins:
            q=s-bins[key]
            js=[(2*q*h+n)//(2*n) for h in hs]
            assert all(Q*abs(q*h-n*j)<n for h,j in zip(hs,js))
            return q,js
        bins[key]=s
    raise AssertionError('pigeonhole')

def multiply(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def build(base,other,H,parents,js,ds,ws):
    polys=[]; vals=[]; es=[]; budgets=[]
    for i in range(len(parents)):
        children=[j for j in range(i) if parents[j]==i]
        p=[F(0)]*js[i]+[F(base)**ds[i]*other**ws[i]]
        for j in children:p=multiply(p,polys[j])
        p[0]-=1
        h=js[i]*H+ds[i]
        v=base**h*other**ws[i]*prod(vals[j] for j in children)-1
        E=max(0,-ds[i])+sum(es[j] for j in children)
        L=1+abs(ds[i])+3*ws[i]+sum(budgets[j] for j in children)
        assert h>=1 and v>=1 and p[0].denominator==1 and p[0]%2==1
        assert sum(x*base**(H*j) for j,x in enumerate(p))==v
        integral=[x*base**E for x in p]
        assert all(x.denominator==1 for x in integral)
        assert sum(abs(x) for x in integral)<=base**L
        assert len(p)-1==js[i]+sum(len(polys[j])-1 for j in children)
        polys.append(p);vals.append(v);es.append(E);budgets.append(L)
    return polys[-1],vals[-1],es[-1],budgets[-1]

def bareiss(A):
    A=[list(row) for row in A]; sign=1; prev=1; n=len(A)
    for k in range(n-1):
        if A[k][k]==0:
            j=next((j for j in range(k+1,n) if A[j][k]),None)
            if j is None:return 0
            A[k],A[j]=A[j],A[k];sign=-sign
        p=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v=p*A[i][j]-A[i][k]*A[k][j]
                assert v%prev==0
                A[i][j]=v//prev
        for i in range(k+1,n): A[i][k]=0
        prev=p
    return sign*A[-1][-1]

def sylvester(P,T):
    d=len(P)-1;q=len(T)-1
    P=P[::-1];T=T[::-1]
    return [[0]*i+P+[0]*(q-1-i) for i in range(q)]+[[0]*i+T+[0]*(d-1-i) for i in range(d)]

def main():
    counts=dict(approximation=0,rounded_negative=0,degree=0,tree=0,positive_root=0,prime_value=0,resultant=0,independent_determinant=0,source_divisor=0,threshold=0)
    for k in range(5):
        for _ in range(200):
            n=rng.randrange(20,100000); cuts=sorted([0,n]+[rng.randrange(n+1) for _ in range(k)])
            hs=[cuts[i+1]-cuts[i] for i in range(k)]
            Q=k+3;q,js=approximate(n,hs,Q);H,r=divmod(n,q)
            assert 1<=q<=Q**k and sum(js)<=q and all(0<=j<=q for j in js)
            for h,j in zip(hs,js):
                delta=h-j*H
                assert abs(delta)<=F(n,q*Q)+q
                counts['rounded_negative']+=delta<0
            counts['approximation']+=1;counts['degree']+=1
    x=sp.Symbol('x')
    for base,other in ((2,5),(5,2)):
        for _ in range(150):
            N=rng.randrange(1,5);H=rng.randrange(3,10)
            parents=[rng.randrange(i+1,N) for i in range(N-1)]+[-1]
            js=[rng.randrange(3) for _ in range(N)]
            ds=[rng.randrange(-2,3) if j else rng.randrange(1,4) for j in js]
            ws=[rng.randrange(0,2) if base==2 else 1 for _ in js]
            f,p,E,L=build(base,other,H,parents,js,ds,ws);counts['tree']+=1
            P=[int(v*base**E) for v in f];poly=sp.Poly.from_list(P[::-1],x)
            if len(P)==1:continue
            assert poly.count_roots(0,sp.oo)>0;counts['positive_root']+=1
            if p%base and sp.isprime(p):
                counts['prime_value']+=1
                if H>=L+3:assert poly.is_irreducible
            q=rng.randrange(1,5);r=rng.randrange(q)
            T=[1]+[0]*(q-1)+[base**r]
            N0=int(sp.resultant(poly,sp.Poly.from_list(T[::-1],x)))
            N1=bareiss(sylvester(P,T));assert abs(N0)==abs(N1)
            counts['independent_determinant']+=1
            assert abs(N0)<=base**(q*L+(len(P)-1)*(r+1));counts['resultant']+=1
            if p>1 and sp.isprime(p) and p%base and pow(base,q*H+r,p)==p-1:
                assert N0%p==0;counts['source_divisor']+=1
    # Explicit source-compatible affine controls (not H2 solutions).
    for base,other,H,j,delta,w,q,r in [(2,5,2,1,0,1,9,0),(5,2,1,1,0,1,1,0),(2,5,2,1,0,0,1,0)]:
        f,p,E,L=build(base,other,H,[-1],[j],[delta],[w]);P=[int(v*base**E) for v in f]
        if p>1 and sp.isprime(p) and p%base and pow(base,q*H+r,p)==p-1:
            T=[1]+[0]*(q-1)+[base**r];N0=bareiss(sylvester(P,T));assert N0!=0 and N0%p==0
            counts['source_divisor']+=1
    # Scan bounded affine controls with signed clearing exponents. The full theorem
    # uses no finite search; this supplies source-compatible and irreducibility cases.
    for base,other in ((2,5),(5,2)):
        for H in range(3,11):
            for delta in range(-2,3):
                for w in range(1,3):
                    f,p,E,L=build(base,other,H,[-1],[1],[delta],[w])
                    if p%base==0 or not sp.isprime(p):continue
                    P=[int(v*base**E) for v in f]
                    if H>=L+3:
                        assert sp.Poly.from_list(P[::-1],x).is_irreducible
                        counts['irreducible_controls']=counts.get('irreducible_controls',0)+1
                    order=int(sp.n_order(base,p))
                    if order%2:continue
                    n=order//2;q,r=divmod(n,H)
                    if not 1<=q<=80:continue
                    # Resultant of a linear polynomial from explicit substitution.
                    T=[1]+[0]*(q-1)+[base**r]
                    N0=P[1]**q+base**r*(-P[0])**q
                    assert N0!=0 and N0%p==0 and N0<=base**(q*L+r+1)
                    counts['source_divisor']+=1
    # All exact cutoff comparisons, not sample exponents of actual H2 solutions.
    for k in range(13):
        for t in range(1,9):
            Q=32*t*(k+1);M=Q**k;n=64*t*(k+1)*M*M;R=n//(64*t*M)
            for q in {1,M,max(1,M//2)}:
                H=n//q;L=2*R+k+k*q+F(k*n,q*Q)
                assert q*L<=F(3*n,32*t) and L<=H-3
                assert q*L+q*q<n*F(1,t)
                counts['threshold']+=1
    return counts

if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
