"""Exact reconstruction from a cut and a labelled supply matrix. Python 3, SymPy for factor proposals, Lucas certificates."""
from math import gcd, prod
from functools import lru_cache

from sympy import factorint

@lru_cache(50000)
def prime(p):
    if p==2:
        return True
    for q,_ in factor(p-1):
        for b in range(2,min(500,p)):
            if pow(b,p-1,p)==1 and gcd(pow(b,(p-1)//q,p)-1,p)==1:
                break
        else:
            raise ValueError("Lucas certificate not found")
    return True

@lru_cache(50000)
def factor(n):
    f = tuple((int(p),int(e)) for p,e in factorint(n).items())
    if prod(p**e for p,e in f)!=n or not all(p>=2 and e>0 and prime(p) for p,e in f):
        raise ValueError("bad factorization")
    return f

def sigma(n):
    return prod(p**e+1 for p,e in factor(n))

from sympy import Matrix, eye, Rational, integer_nthroot
from itertools import combinations
from math import lcm
from fractions import Fraction

def reconstruct(A,B,b,C,g):
    # C[i][j] = multiplicity in row i of remaining base j
    # g[j] = initial supply from the core. No remaining bases are inputs.
    k=len(g)
    assert 0<A<B and gcd(A,B)==1 and A%2 and prod(b)==B
    assert all(v>=2 and v%2==0 for v in b)
    assert len(C)==len(b)==k and all(len(row)==k for row in C)
    assert all(v>=0 for row in C for v in row) and min(g)>=0
    assert all(C[i][i]==0 for i in range(k))
    e=[g[j]+sum(row[j] for row in C) for j in range(k)]
    if min(e)==0:
        return None
    M=eye(k)-Matrix(k,k,lambda i,j:Rational(C[i][j],e[j]))
    if not M.det():
        return None
    inv=M.inv()
    if any(v<0 for v in inv):
        return None
    weights=[]
    for i in range(k):
        d=lcm(*(int(v.q) for v in inv.row(i)))
        weights.append((d,[int(v*d) for v in inv.row(i)]))
    def step(U):
        v=b if U is None else [Fraction(y*x,x+1) for y,x in zip(b,U)]
        out=[]
        for d,w in weights:
            z=prod(y**a for y,a in zip(v,w))
            out.append(int(integer_nthroot(z.numerator//z.denominator,d)[0]))
        return out
    L=(1<<k)*(k*B).bit_length()
    U=step(None)
    for rounds in range(1,12*(L+1)+1):
        if min(U)<3:
            return None
        V=step(U)
        if V==U:
            break
        U=V
    if min(U)<3:
        return None
    bases=[]
    for x,a in zip(U,e):
        p,ok=integer_nthroot(x,a)
        if not ok or p<3 or p%2==0 or factor(int(p))!=((int(p),1),):
            return None
        bases.append(int(p))
    if len(set(bases))!=k or gcd(B,prod(bases))!=1:
        return None
    if prod(p**v for p,v in zip(bases,g))!=A:
        return None
    if any(x+1!=y*prod(p**v for p,v in zip(bases,row))
           for x,y,row in zip(U,b,C)):
        return None
    return U,rounds

def ord_at(a,p):
    s=0
    while not a%p:
        a//=p
        s+=1
    return s

def test(n):
    assert sigma(n)==2*n
    odd=[(p,p**e) for p,e in factor(n) if p!=2]
    hits=worst=0
    for k in range(1,len(odd)+1):
        for subset in combinations(odd,k):
            P,T=zip(*subset)
            m=n//prod(T)
            y=Fraction(sigma(m),2*m)
            A,B=y.numerator,y.denominator
            C=[[ord_at(t+1,p) for p in P] for t in T]
            g=[ord_at(A,p) for p in P]
            b=[(t+1)//prod(p**v for p,v in zip(P,row))
               for t,row in zip(T,C)]
            restored=reconstruct(A,B,b,C,g)
            assert restored and tuple(restored[0])==T
            worst=max(worst,restored[1])
            hits+=1
    print(n,hits,worst,flush=True)
    return hits

if __name__=='__main__':
    assert reconstruct(1,2,[2],[[0]],[0]) is None
    assert reconstruct(1,4,[2,2],[[0,1],[1,0]],[0,0]) is None
    assert reconstruct(3,4,[4],[[0]],[1])[0]==[3]
    assert reconstruct(3,8,[8],[[0]],[1]) is None
    print("total",sum(test(n) for n in (6,60,90,87360,146361946186458562560000)))
