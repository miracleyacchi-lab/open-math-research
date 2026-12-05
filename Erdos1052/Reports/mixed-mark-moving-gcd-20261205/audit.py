"""Exact finite regression of the mixed-mark curve specialization.
No proof of the moving-target gcd theorem by testing.
"""
import json
from functools import lru_cache
from fractions import Fraction
from math import prod, gcd, lcm
from itertools import product
import random
import sympy as sp

T,X=sp.symbols('T X')

def factor_poly(q,b,n):
    pol=sp.Poly(T**q+b**n,T,domain=sp.ZZ)
    u,fs=sp.factor_list(pol)
    assert u==1 and all(m==1 for _,m in fs)
    return [f for f,m in fs]

@lru_cache(None)
def source_factors(b,n):
    return sp.factorint(b**n+1)

def local_tree(p,b):
    seen=set()
    def tr(p):
        if p in seen: raise ValueError('collision')
        seen.add(p)
        fs=sp.factorint(p+1)
        if any(j!=1 for r,j in fs.items() if r not in (2,5)):
            raise ValueError('ordinary square')
        return (p,int(fs.get(b,0)),int(fs.get(7-b,0)),tuple(tr(int(r)) for r in sorted(fs) if r not in (2,5)))
    try:t=tr(p)
    except ValueError:return None
    F=prod((Fraction(r+1,r) for r in seen),start=Fraction(1))
    if F>=2:return None
    return t,F

def rows(t):
    yield t
    for v in t[3]:yield from rows(v)

def tree_poly(t,b,marks):
    p,h,w,ch=t; J=marks.get(p,0)
    P=sp.Poly(b**h*(7-b)**w,T,domain=sp.ZZ)
    for c in ch:
        U,k=tree_poly(c,b,marks);P*=U;J+=k
    P-=sp.Poly(T**J,T,domain=sp.ZZ)
    return P,J

@lru_cache(None)
def curve_factors(b,n,q,d):
    assert q%d==0
    # The slow exponent is allowed to be negative. The finite test does not
    # claim that these chosen slow exponents form an asymptotic sequence.
    x=(n+1)//d
    s=n-d*x; v=q//d; x0=b**x
    F=sp.Poly(X**d+sp.Rational(b)**(-s),X,domain=sp.QQ)
    _,fs=sp.factor_list(F)
    normalized=[]
    for f,m in fs:
        f=f.monic(); assert m==1
        r=f.degree(); val=f.eval(x0)
        assert val!=0
        assert all(set(sp.factorint(int(c.q)))<={b} for c in f.all_coeffs())
        # Clear negative powers in f(x0*T^-v) by T^(vr).
        V=sp.Poly(sum(c*x0**i*T**(v*(r-i)) for (i,),c in f.terms()),T,domain=sp.QQ)
        assert V.eval(1)==val and V.degree()==v*r
        W=V.monic(); assert all(c.q==1 for c in W.all_coeffs())
        lead=V.LC(); assert lead!=0
        normalized.append((val,sp.Poly(W,T,domain=sp.ZZ),lead))
    assert sp.expand(prod((W.as_expr() for _,W,_ in normalized)))==T**q+b**n
    return normalized

def vp_num(x,p):
    x=sp.Rational(x); assert x!=0
    def v(n):
        n=abs(int(n));k=0
        while n%p==0:n//=p;k+=1
        return k
    return v(x.p)-v(x.q)

counts=dict(local_roots=0,binomial_factorizations=0,source_prime_checks=0,small_error_checks=0,positive_mark_checks=0,zero_controls=0,curve_partitions=0,curve_prime_factor_checks=0,curve_nondivisibility_checks=0,exponent_identities=0,monomial_clearing_checks=0,exact_direction_profiles=0,subset_mark_checks=0,subset_positive_checks=0,degree_criterion_checks=0,degree_positive_checks=0)
fixtures=[]
for b,max_n in [(2,24),(5,14)]:
    for base_n in range(1,max_n+1):
        for p0 in source_factors(b,base_n):
            if p0 in (2,5):continue
            p=int(p0);v=local_tree(p,b)
            if v is None:continue
            t,F=v; rr=list(rows(t));H=sum(h for _,h,w,ch in rr);W=sum(w for _,h,w,ch in rr)
            assert p*F==b**H*(7-b)**W
            counts['local_roots']+=1
            for n in sorted(set([base_n,3*base_n,5*base_n])):
                assert (b**n+1)%p==0
                for q in range(1,7):
                    if n<q:continue
                    fs=factor_poly(q,b,n);counts['binomial_factorizations']+=1
                    if q%p==0:continue
                    chosen=[U for U in fs if int(U.eval(1))%p==0]
                    assert len(chosen)==1;U=chosen[0]
                    assert U.eval(1)>0
                    counts['source_prime_checks']+=1
                    # exact small-q envelope sufficient for the proof
                    B=b**(n//q)
                    envelope=(B+1)**q<2*B**q
                    all_j={r:(q*h+n//2)//n for r,h,w,ch in rr}
                    err=sum(abs(q*h-n*all_j[r]) for r,h,w,ch in rr)
                    P,J=tree_poly(t,b,all_j)
                    assert P.eval(1)==p and P.degree()<=J
                    if envelope and q+err<n and 4*err<=n:
                        D=U.degree();N=n*D
                        assert N%q==0;N//=q
                        assert abs(int(U.TC()))==b**N
                        assert int(U.eval(1))<2*b**N
                        assert not P.rem(U).is_zero
                        counts['small_error_checks']+=1
                        if J:
                            counts['positive_mark_checks']+=1
                            if len(fixtures)<10:fixtures.append(dict(b=b,n=n,q=q,p=p,J=J,error=err))
                    for r,h,w,ch in rr:
                        jj=all_j[r]
                        if not jj:continue
                        pp,jj0=tree_poly(t,b,{r:jj})
                        er=abs(q*h-n*jj)
                        if envelope and q+er<n and 4*er<=n:
                            assert not pp.rem(U).is_zero
                            counts['subset_mark_checks']+=1;counts['subset_positive_checks']+=1
                    # Independent direct degree criterion, even when small-error
                    # hypotheses fail; p divides U(1) by the preceding test.
                    if int(U.eval(1))>p or J<=U.degree():
                        assert not P.rem(U).is_zero
                        counts['degree_criterion_checks']+=1
                        counts['degree_positive_checks']+=int(J>0)
                    # Curve specialization and preservation of the unique selected factor.
                    # Test all d|q for two host multiples, not an asymptotic fit.
                    if n==base_n or n==3*base_n:
                        for d in sp.divisors(q):
                            groups=curve_factors(b,n,q,int(d));counts['curve_partitions']+=1
                            match=[V for val,V,lc in groups if vp_num(val,p)>0]
                            assert len(match)==1 and match[0].rem(U).is_zero
                            counts['curve_prime_factor_checks']+=1
                            if envelope and q+err<n and 4*err<=n:
                                assert not P.rem(match[0]).is_zero
                                counts['curve_nondivisibility_checks']+=1
# Preserve a genuine old resonance outside the small-error hypothesis:
# t = 13 -> 7; enumerate small nonnegative marks to locate the zero.
t,F=local_tree(13,2)
for j1,j2 in product(range(5),repeat=2):
    P,J=tree_poly(t,2,{13:j1,7:j2})
    U=[f for f in factor_poly(4,2,6) if int(f.eval(1))%13==0][0]
    if P.rem(U).is_zero:
        err=sum(abs(4*h-6*{13:j1,7:j2}[p]) for p,h,w,ch in rows(t))
        assert 4*err>6 or 4+err>=6 or (2**(6//4)+1)**4>=2*(2**(6//4))**4
        counts['zero_controls']+=1
assert counts['zero_controls']>0

# Verify mixed Laurent exponents and fixed rational directions independently
# of factoring. This does not establish rational independence at infinity.
rng=random.Random(1052)
for i in range(1200):
    b=rng.choice([2,5]);d=rng.randint(1,5);x=rng.randint(-3,7);s=rng.randint(-3,7)
    n=s+d*x
    if n<1:s+=1-n;n=1
    y=rng.randint(-5,5);v1=rng.randint(1,4);v2=rng.randint(-3,4);q=d*v1
    # source-aligned identity n=s+d*x; own h=r+A*x+B*y.
    assert Fraction(b)**s*(Fraction(b)**x)**d==b**n
    for _ in range(3):
        A=rng.randint(-4,4);B=rng.randint(-4,4);h=rng.randint(0,15);r=h-A*x-B*y;j=A*v1+B*v2
        w=rng.randint(0,7);gamma=7-b
        a=Fraction(b)**r*(Fraction(b)**x)**A*(Fraction(b)**y)**B*gamma**w
        assert a==b**h*gamma**w
        # evaluate the specialization at a positive rational T, including negative exponents
        tt=Fraction(rng.randint(1,8),rng.randint(1,8))
        assert Fraction(b)**r*(Fraction(b)**x*tt**(-v1))**A*(Fraction(b)**y*tt**(-v2))**B*gamma**w==a*tt**(-j)
        counts['exponent_identities']+=1
    assert (1+Fraction(b)**s*(Fraction(b)**x*tt**(-v1))**d)*tt**q==tt**q+b**n
    counts['monomial_clearing_checks']+=1
for _ in range(1000):
    d=rng.randint(1,7);theta=[Fraction(1,d)]+[Fraction(rng.randint(-12,12),rng.randint(1,17)) for _ in range(rng.randint(0,4))]
    S=lcm(*(v.denominator for v in theta));v=[int(S*x) for x in theta];q=d*v[0];assert q==S
    for k in range(5):
        c=[rng.randint(-5,5) for x in theta];alpha=sum(a*b for a,b in zip(c,theta));j=sum(a*b for a,b in zip(c,v));assert j==q*alpha
        if alpha>=0: assert j>=0
    counts['exact_direction_profiles']+=1
print(json.dumps({'counts':counts,'positive_mark_fixtures':fixtures},sort_keys=True,indent=2))
