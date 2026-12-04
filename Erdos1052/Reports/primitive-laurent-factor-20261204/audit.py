import json
from fractions import Fraction
from math import gcd, prod
from functools import lru_cache
import sympy as sp

Z = sp.Symbol('Z')
counts = dict(factorizations=0, primitive_blocks=0, irreducible_factors=0,
              split_blocks=0, signed_value_pairs=0, factor_envelopes=0,
              constant_term_checks=0, actual_binary_trees=0, actual_five_trees=0,
              binary_local_checks=0, binary_small_denominator_checks=0,
              marked_small_denominator_checks=0, five_local_checks=0,
              nonzero_partial_resultants=0, partial_valuation_checks=0,
              partial_norm_checks=0, recovered_full_zero_cases=0,
              negative_controls=0, degree_threshold_controls=0)

def vp(v, p):
    assert v != 0
    v = abs(int(v)); k = 0
    while v % p == 0:
        v //= p; k += 1
    return k

def signed_value(n0, m, sign):
    ans = Fraction(1)
    for k0 in sp.divisors(m):
        k = int(k0)
        chi = (-1)**((k*k-1)//8)
        value = 2**(n0*k) + 1 + sign*chi*2**((n0*k+1)//2)
        ans *= Fraction(value)**int(sp.mobius(m//k))
    assert ans.denominator == 1 and ans > 0
    return ans.numerator

@lru_cache(None)
def binary_factors(n, q):
    g = gcd(n,q); n0 = n//g; q0 = q//g
    all_factors=[]
    for d0 in sp.divisors(g):
        d=int(d0)
        if (g//d)%2 == 0: continue
        block = sp.Poly(sum(int(c)*2**(n0*(int(sp.totient(2*d))-i))*Z**(q0*i)
                           for (i,),c in sp.Poly(sp.cyclotomic_poly(2*d,Z),Z).terms()), Z)
        coef, pairs = sp.factor_list(block)
        assert coef == 1 and all(m==1 for _,m in pairs)
        factors = [f.monic().set_domain(sp.ZZ) for f,_ in pairs]
        split = d%4==2 and q0%2==0
        assert len(factors)==(2 if split else 1)
        for U in factors:
            D=int(U.degree()); N=n*D//q
            assert (n*D)%q==0
            assert D==q0*int(sp.totient(2*d))//(2 if split else 1)
            assert abs(int(U.eval(0)))==2**N
            counts['constant_term_checks']+=1
            value=int(U.eval(1)); assert value>0
            assert 9*value<80*2**N if split else 5*value<=9*2**N
            counts['factor_envelopes']+=1
            all_factors.append(U); counts['irreducible_factors']+=1
        if split:
            assert sorted(int(U.eval(1)) for U in factors)==sorted(signed_value(n0,d//2,s) for s in [-1,1])
            counts['split_blocks']+=1; counts['signed_value_pairs']+=1
        counts['primitive_blocks']+=1
    assert prod(all_factors,start=sp.Poly(1,Z))==sp.Poly(Z**q+2**n,Z)
    counts['factorizations']+=1
    return tuple(all_factors)

@lru_cache(None)
def closure(p):
    if p in (2,5): return None
    x=p+1; h=vp(x,2); w=vp(x,5); x//=2**h*5**w
    children=[]; seen={p}; F=Fraction(p+1,p)
    for r,m in sp.factorint(x).items():
        if m!=1: return None
        child=closure(int(r))
        if child is None or seen.intersection(child[1]): return None
        children.append(child[0]);seen.update(child[1]);F*=child[2]
    return ((p,h,w,tuple(children)),frozenset(seen),F)

def vertices(T):
    yield T
    for c in T[3]: yield from vertices(c)

def encode(T, beta, j):
    # Return all (signed coefficient, H_I, J_I) terms, no cancellation.
    # A term here represents one ancestor-closed ideal in the full tree.
    p,h,w,C=T
    own,cross=(h,w) if beta==2 else (w,h)
    gamma=7-beta
    terms=[(beta**own*gamma**cross,own,j[p])]
    for child in C:
        terms=[(a*b,H+K,J+L) for a,H,J in terms for b,K,L in encode(child,beta,j)]
    return terms+[(-1,0,0)]

def check_local(T,F,beta,n,q,mode):
    p=T[0]; V=list(vertices(T)); own=lambda v:v[1 if beta==2 else 2]; cross=lambda v:v[2 if beta==2 else 1]
    H=sum(map(own,V)); W=sum(map(cross,V))
    marks={v[0] for v in V} if mode=='nearest' else {max(V,key=own)[0]}
    j={v[0]:((2*q*own(v)+n)//(2*n) if v[0] in marks else 0) for v in V}
    J=sum(j.values()); terms=encode(T,beta,j)
    P=sp.Poly(sum(c*Z**(J-L) for c,K,L in terms),Z)
    assert P.eval(1)==p and P.degree()<=J
    g=gcd(n,q); n0=n//g; q0=q//g
    if beta==2:
        factors=binary_factors(n,q)
        cand=[U for U in factors if int(U.eval(1))%p==0]
        assert cand
        # With exact source order, at least one selected factor lies in the primitive block.
        U=min(cand,key=lambda f:f.degree())
    else:
        U=sp.Poly(sum(int(c)*beta**(n0*(int(sp.totient(2*g))-i))*Z**(q0*i)
                      for (i,),c in sp.Poly(sp.cyclotomic_poly(2*g,Z),Z).terms()),Z)
        assert int(U.eval(1))%p==0
    D=int(U.degree()); assert D<=q
    R=int(sp.resultant(U,P))
    E=sum(abs(q*own(v)-n*j[v[0]]) for v in V)
    safe=(8*q<=n and 4*sum(abs(q*own(v)-n*j[v[0]]) for v in V if v[0] in marks)<=n)
    if beta==2:
        counts['binary_local_checks']+=1
        if safe:
            assert R!=0
            counts['binary_small_denominator_checks']+=1
            counts['marked_small_denominator_checks']+=int(J>0)
        if int(U.eval(1))>p: assert R!=0
        N=n*D//q
        if int(U.eval(1))==p and H<N: assert R!=0
    else:
        counts['five_local_checks']+=1; assert R!=0
    if R:
        assert R%p==0; counts['nonzero_partial_resultants']+=1
        m=min(q*K-n*L for c,K,L in terms)
        assert q*vp(R,beta)>=D*(n*J+m)
        counts['partial_valuation_checks']+=1
        # Raising to q removes the fractional factor D/q.
        assert p**q <= beta**(D*E)*(7-beta)**(q*D*W)*len(terms)**(q*D)
        counts['partial_norm_checks']+=1
        if beta==2 and int(sp.resultant(sp.Poly(Z**q+2**n,Z),P))==0:
            counts['recovered_full_zero_cases']+=1
    return R

# Independent rational polynomial factoring on all parity / gcd patterns.
for n in range(1,49):
    for q in range(1,17): binary_factors(n,q)

# Genuine local prime trees, not claimed as full exact balances.
for beta in (2,5):
    selected=0
    for p0 in sp.primerange(3,12000):
        p=int(p0)
        if p==5: continue
        order=int(sp.n_order(beta,p))
        if order%2: continue
        obj=closure(p)
        if obj is None or obj[2]>=2: continue
        T,seen,F=obj
        n=order//2
        H=sum(v[1 if beta==2 else 2] for v in vertices(T))
        if H>n: continue
        # modest actual denominators to keep exact factorization and resultant work bounded
        qs=set([1,2,4,min(12,max(1,n//8))])
        if n>64 and beta==2 and selected>=30: continue
        if beta==2: counts['actual_binary_trees']+=1
        else: counts['actual_five_trees']+=1
        for q in sorted(qs): check_local(T,F,beta,n,q,'nearest')
        selected+=1
        if selected>=100: break

# Actual small-denominator cases with a nonzero marked exponent. Select only
# a largest-height vertex; the unmarked exponents are paid as residual cost.
for p,n,q in [(1777,37,4),(3061,102,12),(761,190,23),(5113,213,26),(12241,255,31)]:
    T,_,F=closure(p)
    assert F<2 and int(sp.n_order(2,p))==2*n
    v=max(vertices(T),key=lambda v:v[1]); j=(2*q*v[1]+n)//(2*n)
    assert j>0 and 8*q<=n and 4*abs(q*v[1]-n*j)<=n
    assert check_local(T,F,2,n,q,'largest')!=0
    counts['actual_binary_trees']+=1
# A separate synthetic polynomial: full resultant zero, selected factor nonzero.
# Not a forest or an H2 solution. It demonstrates the logical distinction.
U,V=sp.Poly(Z**2-2*Z+2,Z),sp.Poly(Z**2+2*Z+2,Z)
P=U*sp.Poly(Z+4,Z)
assert P.eval(1)==5 and sp.resultant(U*V,P)==0 and sp.resultant(V,P)%5==0 and sp.resultant(V,P)!=0
counts['synthetic_partial_recovery']=1
# Previously documented genuine zero, deliberately outside new small-denominator regime.
T,_,F=closure(13)
assert check_local(T,F,2,6,4,'nearest')==0
counts['negative_controls']+=1
# Exact algebra of degree threshold for integer N=nD/q.
for n in range(8,2000):
    for q in (1,n//8):
        if q<1: continue
        g=gcd(n,q); D=q//g
        N=n*D//q
        assert (q*(N+4)+n//4)//n<=D
        counts['degree_threshold_controls']+=1
print(json.dumps({'status':'PASS','counts':counts,'scope':'Exact SymPy factor/resultant regressions; local prime trees not necessarily full H2 balances. Finite verification is not universal proof.'},indent=2))
