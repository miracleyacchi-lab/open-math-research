"""Exact checks for higher-precision carry and weighted norm theorems.
Local full sources, known E sources and genuine-prime forests with formal cR.
The last are not asserted to arise from beta**n+1 or solve H2.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, gcd, prod
from random import Random
import json
import sympy as sp

@lru_cache(None)
def tree(p):
    fs=sp.factorint(p+1); M=2**fs.pop(2,0)*5**fs.pop(5,0)
    if any(e!=1 for e in fs.values()): raise ValueError('repeated ordinary factor')
    return p,M,tuple(tree(int(k)) for k in sorted(fs))
def nodes(t):
    yield t
    for u in t[2]: yield from nodes(u)
def labels(ts): return [v[0] for t in ts for v in nodes(t)]
def abundance(ps): return prod((F(p+1,p) for p in ps),start=F(1))
def admissible(ts):
    ps=labels(ts)
    return bool(ps) and len(ps)==len(set(ps)) and abundance(ps)<2

def source(beta,n):
    Q=beta**n+1; R=Q; c=1
    while R%(7-beta)==0: R//=7-beta; c*=7-beta
    fs=sp.factorint(R)
    if R==1 or any(e!=1 for e in fs.values()) or max(fs,default=1)>10**8: return None
    try: ts=tuple(tree(int(p)) for p in sorted(fs))
    except ValueError: return None
    return (c,ts) if admissible(ts) else None

def add(a,b,cap=None):
    n=max(len(a),len(b));n=min(n,cap) if cap is not None else n
    return [(a[j] if j<len(a) else 0)+(b[j] if j<len(b) else 0) for j in range(n)]
def mul(a,b,cap=None):
    n=len(a)+len(b)-1;n=min(n,cap) if cap is not None else n
    out=[0]*n
    for i,x in enumerate(a):
        if i>=n:break
        for j,y in enumerate(b[:n-i]):out[i+j]+=x*y
    return out
def pow_series(k,c,q,cap):
    # Exact coefficients of (1-cY)^(k/q); no use of numerical evaluation.
    a=F(1);out=[a]
    for j in range(1,cap):
        a*=F(-c)*(F(k,q)-(j-1))/j
        out.append(a)
    return out

def rec(t,k,c,q,cap):
    p,M,ch=t; P=[M]
    for u in ch:P=mul(P,rec(u,k,c,q,cap),cap)
    return add(P,[-a for a in pow_series(k[p],c,q,cap)],cap)
def forest_poly(ts,k,c,q,cap):
    H=[1]
    for t in ts:H=mul(H,rec(t,k,c,q,cap),cap)
    return H+[0]*(cap-len(H))
def ev(t,k,z,mod=None):
    p,M,ch=t
    if mod is None:return M*prod(ev(u,k,z) for u in ch)-z**k[p]
    return (M*prod(ev(u,k,z,mod) for u in ch)-pow(z,k[p],mod))%mod

def hensel(R,c,q,t):
    assert gcd(R,q)==1
    a=1;Q=c*R
    for j in range(1,t):
        m=R**j;mod=m*R;v=(pow(a,q,mod)+Q-1)%mod
        assert v%m==0
        a+=(-v//m*pow(q*pow(a,q-1,R),-1,R)%R)*m
    assert (pow(a,q,R**t)+Q-1)%(R**t)==0
    return a

def carry(coefs,R,q,t):
    ms=[1]
    for j in range(1,t):
        a=coefs[j]*q**(2*j); assert a.denominator==1
        m,r=divmod(int(a)+q*q*ms[-1],R)
        if r:return None
        ms.append(m)
    return ms

def upper_majorant(ts,k,c,r):
    return prod((1+F(max(1,(1+c*r)**k[p]-1),p) for p in labels(ts)),start=F(1))
def weight_cost(ts,k,c,r):
    return sum((F((1+c*r)**k[p]-2,p+1) for p in labels(ts) if k[p]>0),F(0))

def ancestors(ts):
    out={}
    def visit(t,a):
        p=t[0];out[p]=a
        for u in t[2]:visit(u,a+(p,))
    for t in ts:visit(t,())
    return out

def independent_antichain_value(ts,k,z):
    # Direct sum over ALL nonempty vertex subsets. The deepest elements
    # of each subset form its unique antichain. This is independent of
    # the recursive polynomial evaluation.
    A=ancestors(ts);ps=list(A);val=F(1)
    for mask in range(1,1<<len(ps)):
        B=[p for j,p in enumerate(ps) if mask>>j&1]
        frontier=[p for p in B if not any(p in A[u] for u in B)]
        val+=prod((1-z**k[p] for p in frontier),start=F(1))/prod(B)
    return val

def derivative(ts,k):
    A=ancestors(ts)
    weights={p:prod((F(u+1,u) for u in a),start=F(1))/p for p,a in A.items()}
    d=sum((weights[p]*k[p] for p in A),F(0))
    s=sum((weights[p] for p in A if k[p]>0),F(0))
    return d,s

def exp_root_only(ts,c,q,t,max_k=5000):
    # A designated simple root is common modulo R**t; at each root p,
    # lift its exponent digit by digit, leaving all lower marks zero.
    R=prod(v[0] for v in ts);alpha=hensel(R,c,q,t)
    ks={p:0 for p in labels(ts)}
    for tr in ts:
        p=tr[0];mod=p**t;a=alpha%mod
        if (a-1)%(p*p)==0:raise ValueError('not a simple unit generator')
        target=(p+1)%mod;k=0
        for i in range(1,t):
            mi=p**i;mj=mi*p;ratio=target*pow(pow(a,k,mj),-1,mj)%mj
            gen=pow(a,p**(i-1),mj)
            assert (ratio-1)%mi==0 and (gen-1)%mi==0
            k+=((ratio-1)//mi*pow((gen-1)//mi,-1,p)%p)*p**(i-1)
        if k>max_k:return None
        ks[p]=k
    return ks

C=dict(actual_local_sources=0,artificial_source_forests=0,q1_profiles=0,q1_full_lifts_t_ge_2=0,q1_c1_gap_profiles=0,q1_c1_zero_last_carry=0,q1_c_gt_1_full_lifts=0,q1_bounded_precision_checks=0,q1_weighted_cost_checks=0,q1_exact_carry_checks=0,antichain_value_checks=0,q1_infinite_precision_outside_gap=0,arbitrary_q_profiles=0,arbitrary_q_carry_checks=0,arbitrary_q_coeff_divisibilities=0,arbitrary_q_full_lifts_t_ge_2=0,arbitrary_q_composition_checks=0,arbitrary_q_large_R_full_lifts=0,arbitrary_q_norm_checks=0,arbitrary_q_constructed_lifts=0,constructed_q1_lifts=0,known_E_coupled_checks=0)
examples=[];rng=Random(202612051052)

def check_q1(c,ts,k,tag,check_expansion=False):
    R=prod(t[0] for t in ts);Q=c*R;ps=labels(ts);F0=abundance(ps);K=max(k.values())
    # Degree at most the sum of marks; use actual full polynomial.
    H=forest_poly(ts,k,c,1,sum(k.values())+1)
    assert H[0]==R and all(a.denominator==1 for a in H)
    assert all(int(a)%c**j==0 for j,a in enumerate(H) if j>0)
    g=[a/R for a in H];M=upper_majorant(ts,k,c,2)
    norm=sum((abs(a)*2**j for j,a in enumerate(g)),F(0));assert norm<=M
    if K:
        u=(1+2*c)**K-1
        # Compare the rational product bound exactly with F0**u for
        # moderate exponents; large-exponent case follows by Bernoulli.
        if u<=5000:assert M<=F0**u
    else: assert H[0]==R and all(a==0 for a in H[1:])
    val=0
    for a in reversed(H):val=val*R+a
    independent=prod(ev(t,k,1-Q) for t in ts);assert val==independent
    if check_expansion:
        for z in (F(0),F(1,2),F(3,2)):
            actual=prod((F(ev(t,k,z),t[0]) for t in ts),start=F(1))
            assert independent_antichain_value(ts,k,z)==actual
            C['antichain_value_checks']+=1
    C['q1_profiles']+=1
    gap=F0<=F(313,157)*(1-F(1,R))
    if c==1 and gap:C['q1_c1_gap_profiles']+=1
    # Check up to t=40, even in a zero-evaluation fixture outside the gap.
    if val==0:
        tmax=40
        if c==1 and not gap:C['q1_infinite_precision_outside_gap']+=1
        else:raise AssertionError('unexpected zero in covered scope')
    else:
        tmax=0;v=int(val)
        while v%R==0:v//=R;tmax+=1
        assert tmax>=1
    for t in range(1,min(tmax+1,40)+1):
        hh=H+[0]*max(0,t-len(H));hh=list(map(F,hh))
        m=carry(hh,R,1,t)
        assert (m is not None)==(int(val)%R**t==0)
        C['q1_exact_carry_checks']+=1
        if m is None:continue
        assert all(abs(x)*2**j<=norm for j,x in enumerate(m))
        if c>1:assert all(gcd(x,c)==1 for x in m)
        if t<2:continue
        C['q1_full_lifts_t_ge_2']+=1
        assert K>=1
        if c>1:
            assert M>=2**(t-1) and t<=(1+2*c)**K-1
            C['q1_c_gt_1_full_lifts']+=1;C['q1_bounded_precision_checks']+=1;C['q1_weighted_cost_checks']+=1
        elif gap:
            u=3**K-1;L=(max(K,157)-1).bit_length();assert t<=u+L
            C['q1_bounded_precision_checks']+=1
            d,S=derivative(ts,k);lam=1-F(1,R);B=weight_cost(ts,k,1,2)
            f1=sum(g,F(0));assert d>=lam and f1>=1+S and f1<=F0 and B>0
            assert S>=3*d*d/(8*B)
            if m[-1]:assert M>=2**(t-1)
            else:
                C['q1_c1_zero_last_carry']+=1
                Lval=sum(m);diff=abs(f1/lam-Lval)
                delta=min(F(3,16)/B,F(1,157))
                assert diff>=delta and diff<=M*F(1,2**t)/lam
            C['q1_weighted_cost_checks']+=1
    return tmax

def compose_truncated(a,v,t):
    out=[F(0)]*t
    for x in reversed(a[:t]):
        out=mul(out,v,t);out[0]+=x
    return out+[0]*(t-len(out))

def check_any_q(c,ts,k,q,tmax=6,constructed=False):
    R=prod(v[0] for v in ts);assert gcd(q,R)==1
    A=forest_poly(ts,k,c,q,tmax)
    assert A[0]==R
    for j,a in enumerate(A):
        b=a*q**(2*j);assert b.denominator==1 and int(b)%c**j==0
        C['arbitrary_q_coeff_divisibilities']+=1
    H=forest_poly(ts,k,c,1,tmax)
    v=[0]+[(-1)**(j+1)*comb(q,j)*c**(j-1) for j in range(1,min(q,tmax-1)+1)]
    assert compose_truncated(A,v,tmax)==H
    C['arbitrary_q_profiles']+=1
    if constructed:C['arbitrary_q_constructed_lifts']+=1
    alpha=hensel(R,c,q,tmax);val=prod(ev(tr,k,alpha,R**tmax) for tr in ts)%R**tmax
    r=2*q*q;V=((1+c*r)**q-1)//c
    M=upper_majorant(ts,k,c,r)
    for t in range(1,tmax+1):
        m=carry(A,R,q,t);assert (m is not None)==(val%R**t==0)
        C['arbitrary_q_carry_checks']+=1
        if m is None or t<2:continue
        C['arbitrary_q_full_lifts_t_ge_2']+=1
        L=[F(a,q**(2*j)) for j,a in enumerate(m)]
        h=compose_truncated(L,v,t)
        # H/R=(1-v/R)*L(v) modulo Y^t.
        vv=[F(1)]+[-F(a,R) for a in v[1:]]
        assert mul(h,vv,t)==[a/R for a in H[:t]]
        C['arbitrary_q_composition_checks']+=1
        ell=next((int(p) for p in sp.factorint(c) if q%p),None)
        if ell is None:continue
        for j,b in enumerate(h):
            a=b*q**(2*j);assert a.denominator==1 and int(a)%ell!=0
        if R>=2*V:
            C['arbitrary_q_large_R_full_lifts']+=1
            assert 2**(t-2)<=M
            K=max(k.values());assert t<=(1+2*c*q*q)**K
            C['arbitrary_q_norm_checks']+=1
    if constructed:assert val%R**min(tmax,3 if constructed==3 else 2)==0

fixtures=[]
for beta in (2,5):
    for n in range(1,31):
        x=source(beta,n)
        if x is None:continue
        c,ts=x;fixtures.append((c,ts,f'actual beta={beta},n={n}'));C['actual_local_sources']+=1
# Genuine local prime trees but artificial cR (not beta**n+1 in general).
for p0 in sp.primerange(3,300):
    p=int(p0)
    if p==5:continue
    try:ts=(tree(p),)
    except ValueError:continue
    if not admissible(ts):continue
    for c in (1,2,5,25):
        if gcd(c,p)==1:
            fixtures.append((c,ts,f'formal cR, root={p}'));C['artificial_source_forests']+=1

for idx,(c,ts,tag) in enumerate(fixtures):
    ps=labels(ts);R=prod(t[0] for t in ts)
    # Random bounded marks, plus precision-two (and some precision-three)
    # deliberately constructed at roots. No full H2 solutions are implied.
    cases=[{p:0 for p in ps}]
    for K in (1,2,3,5):
        cases.extend({p:rng.randrange(K+1) for p in ps} for _ in range(3))
    for t in (2,3):
        k=exp_root_only(ts,c,1,t,max_k=150)
        if k is not None:cases.append(k);C['constructed_q1_lifts']+=1
    for j,k in enumerate(cases):
        t=check_q1(c,ts,k,tag,check_expansion=(j==1))
        if len(examples)<10 and t>=3 and t<40:examples.append(dict(tag=tag,c=c,R=str(R),K=max(k.values()),precision=t,marks=k))
    for q in (2,3,5,7):
        if gcd(q,R)!=1:continue
        for _ in range(2):check_any_q(c,ts,{p:rng.randrange(5) for p in ps},q)
        k=exp_root_only(ts,c,q,2,max_k=1000)
        if k is not None:check_any_q(c,ts,k,q,constructed=2)
        k=exp_root_only(ts,c,q,3,max_k=5000)
        if k is not None and idx%8==0:check_any_q(c,ts,k,q,constructed=3)
# Large artificial cR: actual disjoint prime leaves, but not a power-plus-one
# source. These deliberately exercise the R>=2V_r branch for q>1.
for c,qq,roots in [(2,3,[7,19,31,127]),(2,5,[3,7,19,31,79,127,199]),(5,2,[3,7,19,31,79,127]),(5,3,[7,19,31,79,127,199])]:
    ts=tuple(tree(p) for p in roots);assert admissible(ts) and all(not t[2] for t in ts)
    R=prod(roots);r=2*qq**2;assert R>=2*((1+c*r)**qq-1)//c
    for precision in (2,3):
        k=exp_root_only(ts,c,qq,precision,max_k=100000)
        if k is not None:check_any_q(c,ts,k,qq,constructed=precision)
# Exact known E examples (outside H2), validate the coupled c>1 inequality
# for any actually lifted full-source profiles, not hypothetical large exponents.
for a,e in [(6,1),(18,4)]:
    s2=source(2,a);s5=source(5,e);assert s2 and s5
    c2,T2=s2;c5,T5=s5;F2=abundance(labels(T2));F5=abundance(labels(T5));assert F2*F5<2
    for _ in range(5):
        ts=[];us=[]
        for c,T in (s2,s5):
            k=exp_root_only(T,c,1,2,max_k=5000)
            # Only modular check: full polynomials are not expanded at large degrees.
            R=prod(u[0] for u in T);alpha=1-c*R
            assert all(ev(u,k,alpha,R*R)%u[0]**2==0 for u in T)
            K=max(k.values());ts.append(2);us.append((1+2*c)**K-1)
        assert sum((F(t-1,u) for t,u in zip(ts,us)),F(0))<1
        C['known_E_coupled_checks']+=1
print(json.dumps(dict(counts=C,examples=examples),indent=2,sort_keys=True))
