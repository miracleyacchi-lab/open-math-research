from functools import lru_cache
from math import gcd, prod
from fractions import Fraction
from itertools import product
import random, json
import sympy as s
z=s.Symbol('z')
rng=random.Random(105220261205)

@lru_cache(None)
def tree(p,b):
    fs=s.factorint(p+1); h=int(fs.pop(b,0)); w=int(fs.pop(7-b,0))
    if any(a!=1 for a in fs.values()): raise ValueError
    return (p,h,w,tuple(tree(int(c),b) for c in sorted(fs)))

def vertices(t):
    yield t
    for c in t[3]: yield from vertices(c)

def weights(t,b,A=1):
    yield A
    p,h,w,ch=t; M=b**h*(7-b)**w
    for i,c in enumerate(ch):
        yield from weights(c,b,A*M*prod(v[0] for j,v in enumerate(ch) if j!=i))

def eval_tree(t,b,k,u,mod):
    p,h,w,ch=t; j=next(k)
    return (b**h*(7-b)**w*prod(eval_tree(c,b,k,u,mod) for c in ch)-pow(u,j,mod))%mod

def poly_tree(t,b,ks):
    p,h,w,ch=t;k=next(ks)
    return s.Poly(b**h*(7-b)**w,z)*prod((poly_tree(c,b,ks) for c in ch), start=s.Poly(1,z))-s.Poly(z**k,z)

def vp(a,p):
    assert a!=0
    k=0
    while a%p==0: a//=p;k+=1
    return k

def root_lift(b,n,q,p,t):
    assert pow(b,n,p)==p-1 and pow(b,n,p*p)!=p*p-1 and q%p
    alpha=1
    for i in range(1,t):
        mi=p**i; mj=mi*p
        v=(pow(alpha,q,mj)+pow(b,n,mj))%mj
        assert v%mi==0
        alpha += (-v//mi * pow(q*pow(alpha,q-1,p),-1,p)%p)*mi
    assert alpha%p==1 and (pow(alpha,q,p**t)+pow(b,n,p**t))%(p**t)==0
    if t>=2: assert (alpha-1)%(p*p)!=0
    return alpha

def exponent_lift(alpha,target,p,t):
    assert alpha%p==target%p==1
    k=0
    for i in range(1,t):
        mi=p**i; mj=mi*p
        ratio=target*pow(pow(alpha,k,mj),-1,mj)%mj
        gen=pow(alpha,p**(i-1),mj)
        assert (ratio-1)%mi==0 and (gen-1)%mi==0 and ((gen-1)//mi)%p
        k += ((ratio-1)//mi*pow((gen-1)//mi,-1,p)%p)*p**(i-1)
    assert 0<=k<p**(t-1) and pow(alpha,k,p**t)==target%(p**t)
    return k

def target_at(t,b,low,alpha,mod):
    p,h,w,ch=t;it=iter(low)
    return b**h*(7-b)**w*prod(eval_tree(c,b,it,alpha,mod) for c in ch)%mod

# Exact algebraic comparison for x=beta^(n/q).  Compare E^q against an integer.
def energy_comparison(Q,b,n,q,threshold):
    g=gcd(n,q); q0=q//g; n0=n//g; D=s.Poly(z**q0-b**n0,z)
    E=s.Poly.from_dict({(2*r[0],):int(c)**2 for r,c in Q.terms()},z)
    a=E.rem(D); accum=s.Poly(1,z); k=q
    while k:
        if k&1: accum=(accum*a).rem(D)
        a=(a*a).rem(D);k//=2
    R=accum-s.Poly(threshold,z);R=R.rem(D)
    if R.is_zero:return 0
    ts=[(r[0],int(c)) for r,c in R.terms()]
    k,exact=s.integer_nthroot(b**n0,q0)
    if exact:
        v=sum(c*int(k)**j for j,c in ts); return (v>0)-(v<0)
    lo=Fraction(int(k));hi=lo+1
    while True:
        a=sum(c*(lo if c>=0 else hi)**j for j,c in ts)
        bnd=sum(c*(hi if c>=0 else lo)**j for j,c in ts)
        if a>0:return 1
        if bnd<0:return -1
        mid=(lo+hi)/2
        if mid**q0<b**n0:lo=mid
        else:hi=mid

def result_check(t,b,n,q,ks,p,precision=1):
    P=poly_tree(t,b,iter(ks));T=s.Poly(z**q+b**n,z);Q=P.rem(T)
    R=abs(int(s.resultant(T,Q)))
    assert P.eval(1)==p and R and R%p**precision==0
    bv=min(q*vp(int(c),b)+n*r[0] for r,c in Q.terms())
    assert vp(R,b)==bv # gcd(n,q)=1 in all calls
    assert energy_comparison(Q,b,n,q,R**2)>=0
    assert energy_comparison(Q,b,n,q,p**(2*precision)*b**(2*bv))>=0
    return R,bv,Q

C=dict(local_trees=0,binary_trees=0,five_trees=0,unrestricted_binary_trees=0,
       square_source_skips=0,nonvanishing_checks=0,unrestricted_binary_checks=0,
       hensel_lift_checks=0,derivative_checks=0,unique_exponent_digit_checks=0,
       precision_two_resultants=0,precision_three_or_four_resultants=0,small_lift_examples=0,
       derivative_polynomial_checks=0,selected_factor_checks=0,selected_nonpositive_checks=0,
       exact_energy_checks=0)
examples=[]
for b in (2,5):
    for p0 in s.primerange(3,1500):
        p=int(p0)
        if p in (2,5):continue
        order=int(s.n_order(b,p))
        if order%2 or order>180:continue
        n=order//2
        if pow(b,n,p*p)==p*p-1:C['square_source_skips']+=1;continue
        try:t=tree(p,b)
        except ValueError:continue
        vs=list(vertices(t)); ps=[u[0] for u in vs]
        if len(ps)!=len(set(ps)) or len(ps)>7 or prod(u+1 for u in ps)>=2*prod(ps):continue
        C['local_trees']+=1; C['binary_trees' if b==2 else 'five_trees']+=1
        C['unrestricted_binary_trees']+=int(b==2 and t[2]==0)
        A=list(weights(t,b));assert A[0]==1
        S=(b**n+1)//p; assert S%p
        for q in (1,2,3,4,5,7,8,9,11):
            if gcd(n,q)!=1 or q%p==0:continue
            alpha=root_lift(b,n,q,p,4); C['hensel_lift_checks']+=1
            assert (alpha-1+p*S*pow(q,-1,p*p))%(p*p)==0
            # independent assignments, including zeros and nonpositive real evaluations
            profiles=[tuple(0 for _ in vs)]
            profiles += [tuple(rng.randrange(q) for _ in vs) for __ in range(3)]
            profiles=list(dict.fromkeys(profiles))
            for ks in profiles:
                val=eval_tree(t,b,iter(ks),alpha,p*p)
                expected=(p*(1+S*pow(q,-1,p)*sum(a*k for a,k in zip(A,ks))))%(p*p)
                assert val==expected; C['derivative_checks']+=1
                P=poly_tree(t,b,iter(ks)); assert P.diff().eval(1)==-sum(a*k for a,k in zip(A,ks)); C['derivative_polynomial_checks']+=1
                result_check(t,b,n,q,ks,p); C['nonvanishing_checks']+=1; C['exact_energy_checks']+=1
                C['unrestricted_binary_checks']+=int(b==2 and t[2]==0)
            # arbitrary lower marks, exact root exponent to precision 2,3,4.
            lowers=[tuple(0 for _ in vs[1:]),tuple(rng.randrange(q+1) for _ in vs[1:])]
            for low in dict.fromkeys(lowers):
                prev=None
                for precision in (2,3,4):
                    mod=p**precision;target=target_at(t,b,low,alpha,mod)
                    k=exponent_lift(alpha,target,p,precision)
                    if prev is not None:assert k%(p**(precision-2))==prev
                    prev=k
                    assert eval_tree(t,b,iter((k,)+low),alpha,mod)==0
                    assert eval_tree(t,b,iter((k+1,)+low),alpha,mod)!=0
                    C['unique_exponent_digit_checks']+=1
                    if precision==2:assert k==(-q*pow(S,-1,p)-sum(a*x for a,x in zip(A[1:],low)))%p
                    # keep exact resultant computations modest; modular lifting itself is not size limited.
                    if k<=24 and (p<b**n+1 or k<q or (b==5 or t[2]>0)):
                        R,B,Q=result_check(t,b,n,q,(k,)+low,p,precision)
                        C['precision_two_resultants' if precision==2 else 'precision_three_or_four_resultants']+=1
                        C['exact_energy_checks']+=1
                        if k<q and precision==2:
                            C['small_lift_examples']+=1
                            row=dict(beta=b,p=p,n=n,q=q,marks=[k,*low],root_exponent=k,precision=vp(R,p),beta_valuation=B,normalized_resultant=str(R//b**B))
                            if len(examples)<12:examples.append(row)
            # general q selected factor test also for q not coprime to n below
        for q in (2,3,4,6,8):
            T=s.Poly(z**q+b**n,z)
            for U,mult in s.factor_list(T)[1]:
                assert mult==1 and U.is_monic
                if int(U.eval(1))%p:continue
                d=U.degree();assert s.Poly(U.as_expr()-z**d,z,modulus=b).is_zero
                for kroot in sorted(set([0,d-1,d,d+1])):
                    if int(U.eval(1))<=p and kroot>=d:continue
                    ks=(kroot,)+tuple(rng.randrange(q+1) for _ in vs[1:])
                    P=poly_tree(t,b,iter(ks));R=abs(int(s.resultant(U,P)));assert R and R%p==0
                    C['selected_factor_checks']+=1
                    # Nonpositive at x can be certified simply when a leaf/root polynomial is negative at x>=beta (if n>=q).
                    if n%q==0 and P.eval(b**(n//q))<=0:C['selected_nonpositive_checks']+=1
print(json.dumps({'counts':C,'small_precision_two_examples':examples},sort_keys=True,indent=2))
