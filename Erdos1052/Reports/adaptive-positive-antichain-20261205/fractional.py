from functools import lru_cache
from itertools import product
from fractions import Fraction as F
from math import prod,gcd
import json
import sympy as s
z=s.Symbol('z')
@lru_cache(None)
def tree(p,b):
    fs=s.factorint(p+1); h=int(fs.pop(b,0)); w=int(fs.pop(7-b,0))
    if any(v!=1 for v in fs.values()):raise ValueError
    return p,h,w,tuple(tree(int(c),b) for c in sorted(fs))
def nodes(t):
    yield t
    for c in t[3]:yield from nodes(c)
@lru_cache(None)
def H(t):return t[1]+sum(H(c) for c in t[3])
@lru_cache(None)
def W(t):return t[2]+sum(W(c) for c in t[3])
@lru_cache(None)
def sign_at(P,b,n,q):
    # x is the positive real root of X^(q/g)-b^(n/g). Irreducible by the valuation argument in PROOF.md.
    g=gcd(n,q); m=q//g; N=b**(n//g)
    P=P.rem(s.Poly(z**m-N,z))
    if P.is_zero:return 0
    terms=[(k[0],int(c)) for k,c in P.terms()]
    k,exact=s.integer_nthroot(N,m)
    if exact:
        a=sum(c*int(k)**j for j,c in terms);return (a>0)-(a<0)
    lo=F(int(k));hi=lo+1
    while True:
        lower=sum(c*(lo if c>=0 else hi)**j for j,c in terms)
        upper=sum(c*(hi if c>=0 else lo)**j for j,c in terms)
        if lower>0:return 1
        if upper<0:return -1
        mid=(lo+hi)/2
        if mid**m<N:lo=mid
        else:hi=mid
@lru_cache(None)
def state(t,b,n,q):
    p,h,w,ch=t;M=b**h*(7-b)**w;out=[]
    for cc in product(*(state(c,b,n,q) for c in ch)):
        K=sum(v[0] for v in cc);D0=sum(v[1] for v in cc);C0=M*prod(v[2] for v in cc)
        U=s.Poly(M,z)
        for v in cc:U*=v[3]
        j=0
        while b**(n*j)<(p+1)**q:
            J=K+j;P=U-s.Poly(z**J,z)
            if sign_at(P,b,n,q)<=0:break
            D=max(q*H(t)-n*J,D0);C=p if not J else C0
            assert 0<=D<=q*H(t) and P.eval(1)==p and P.degree()<=J
            assert int(P.nth(0) if J else P.eval(1))==C
            assert b**(n*J)<(b**H(t)*(7-b)**W(t))**q
            out.append((J,D,C,P));j+=1
    return tuple(out)
def greedy(t,b,n,q,stats):
    p,h,w,ch=t;M=b**h*(7-b)**w;cc=[greedy(c,b,n,q,stats) for c in ch];K=sum(v[0] for v in cc);D0=sum(v[1] for v in cc);C0=M*prod(v[2] for v in cc);U=s.Poly(M,z)
    for v in cc:U*=v[3]
    j=0
    while sign_at(U-s.Poly(2*z**(K+j+1),z),b,n,q)>=0:j+=1
    J=K+j;P=U-s.Poly(z**J,z);D=max(q*H(t)-n*J,D0);C=p if not J else C0
    assert sign_at(P-s.Poly(z**J,z),b,n,q)>=0
    assert (J,D,C,P) in state(t,b,n,q)
    if b==5:
        assert J>=q*H(t)//n
        stats['five_greedy_subtree_checks']+=1
        stats['five_strict_degree_increase']+=int(J>q*H(t)//n)
    return J,D,C,P
stats=dict(local_trees=0,fractional_scales=0,states=0,exact_resultants=0,five_greedy_subtree_checks=0,five_strict_degree_increase=0,greedy_states=0,zero_sign_cases=0)
for b in (2,5):
    for p0 in s.primerange(3,800):
        p=int(p0)
        if p in (2,5):continue
        o=int(s.n_order(b,p));n=o//2
        if o%2 or o>100:continue
        try:t=tree(p,b)
        except ValueError:continue
        ns=list(nodes(t));ps=[u[0] for u in ns]
        if len(ps)!=len(set(ps)) or prod(v+1 for v in ps)>=2*prod(ps):continue
        stats['local_trees']+=1
        for q in (2,3,4,5,7,8,9):
            if n%q==0:continue
            g=gcd(n,q);n0=n//g;q0=q//g;m=o//gcd(o,n0)
            phi=s.Poly(s.cyclotomic_poly(m,z),z);f=phi.degree();d=q0*f;B=sum(abs(int(a)) for a in phi.all_coeffs())
            V=s.Poly.from_dict({(q0*(f-i),):int(a)*b**(n0*i) for i,a in enumerate(phi.all_coeffs())},z)
            assert V.eval(1)%p==0 and s.Poly(z**q+b**n,z).rem(V).is_zero
            stats['fractional_scales']+=1
            assert sign_at(s.Poly(z**q0-b**n0,z),b,n,q)==0;stats['zero_sign_cases']+=1
            for J,D,C,P in state(t,b,n,q):
                R=abs(int(s.resultant(V,P)));assert R>0 and R%p==0
                k=(d*(q*H(t)-D)+q-1)//q
                assert R%b**k==0
                T=R//b**k;assert T%p==0
                assert T**q*b**(d*(q*H(t)-D))<=C**(d*q)*B**(J*q)
                stats['states']+=1;stats['exact_resultants']+=1
            greedy(t,b,n,q,stats);stats['greedy_states']+=1
print(json.dumps(stats,sort_keys=True,indent=2))
