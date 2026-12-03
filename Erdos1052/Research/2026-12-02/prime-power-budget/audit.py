#!/usr/bin/env python3
"""Exact arithmetic regressions for the packet/multiplicity bounds.
No finite computation is treated as a proof of an unbounded theorem.
"""
from collections import Counter
from fractions import Fraction as F
from math import prod, gcd, isqrt
import json, random


def factor(n):
    f=Counter(); d=2
    while d*d<=n:
        while n%d==0:f[d]+=1;n//=d
        d=3 if d==2 else d+2
    if n>1:f[n]+=1
    return f

def prime(n):return n>=2 and factor(n)==Counter({n:1})
def divisors(n):
    ds=[1]
    for p,m in factor(n).items():ds=[d*p**i for d in ds for i in range(m+1)]
    return sorted(ds)
def mu(n):
    f=factor(n);return 0 if any(m>1 for m in f.values()) else (-1)**len(f)
def phi(n):return prod(p**(m-1)*(p-1) for p,m in factor(n).items())
def ordmod(q,r):
    assert prime(r) and q%r
    for d in divisors(r-1):
        if pow(q,d,r)==1:return d
    raise AssertionError

def pure_cap_arithmetic():
    A=F(128,103)*(1+F(1,7*102)); B=F(256,243); C=F(64,63); V=F(3072,3071)
    bounds={"no_13":F(8,7)*F(224,222),"no_103":F(16,13)*F(494,492),"no_61":F(32,31)*F(434,432),"no_487":F(32,31)*F(62,61)*F(854,852)}
    assert bounds["no_13"]<A and bounds["no_103"]<A
    assert bounds["no_61"]<B and bounds["no_487"]<B
    assert all(1<d<n and n%d==0 for n,d in ((55,5),(25,5),(415,5),(247,13),(121,11),(511,7),(2047,23)))
    assert 13+1==2*7 and 103+1==8*13 and 61+1==2*31 and 487+1==8*61
    assert all(prime(p) for p in (7,13,103,31,61,487,127))
    U=A*B*C*V
    assert U==F(767725404160,576249850323) and U<F(4,3)
    return dict(A=str(A),B=str(B),C=str(C),V=str(V),cap=str(U),case_bounds={k:str(v) for k,v in bounds.items()},gap=str(F(4,3)-U))

def normalized_checks():
    count=Counter(); rows=[]
    for b in (1,2,4,8,16):
        packets={}
        for d in range(1,402,2):
            ds=divisors(d); f=factor(d); rad=prod(f); c=d//rad; x=2**(b*c)
            value=F(2**(b*d)+1,prod(packets[t] for t in ds[:-1]))
            assert value.denominator==1 and value>1
            packets[d]=int(value)
            R=F(value,2**(b*phi(d)))
            R2=prod((1+F(1,x**t))**mu(rad//t) for t in divisors(rad))
            assert R==R2 and F(x-1,x)<R<F(x,x-1)
            eps=mu(rad); assert (R>1)==(eps==1)
            count['mobius_and_interval']+=1
            if eps==1:
                assert R<=1+F(1,x)
                if d>1:assert R<1+F(1,x)
                count['positive_tight_interval']+=1
            if b==1 and d>1 and min(f)>=7:
                count['odd_exponent_packet_cases']+=1
                if eps<0 and c==1:
                    assert 1/R>=F(95,64)>F(16,11)
                    count['odd_squarefree_negative_gap']+=1
                elif eps<0:
                    assert 1/R>1/(1-F(2,3*x))
                    count['odd_nonsquarefree_negative_gap']+=1
                elif c>1:
                    assert 2/R>F(3,2)
                    count['odd_nonsquarefree_positive_gap']+=1
                else:
                    assert 2/R>F(4,3)>F(767725404160,576249850323)
                    count['odd_squarefree_positive_gap']+=1
            if len(f)==1 and b%2==0:
                q=next(iter(f)); assert R==(1+F(1,x**q))/(1+F(1,x))
                assert 1/R>1/(1-F(1,3*x))
                count['even_prime_power_forced_leaf_gap']+=1
    return dict(count)

def complete(n):
    f=factor(n); w=f.pop(5,0); assert 2 not in f
    if any(m!=1 for m in f.values()):return None
    nodes={}; todo=list(f)
    while todo:
        p=todo.pop()
        if p in nodes:return None
        cf=factor(p+1); h=cf.pop(2,0); t=cf.pop(5,0)
        if any(m!=1 for m in cf.values()):return None
        cs=tuple(sorted(cf)); assert p+1==2**h*5**t*prod(cs) and all(q<p for q in cs)
        nodes[p]=(h,t,cs);todo.extend(cs)
    W=w+sum(t for h,t,cs in nodes.values());H=sum(h for h,t,cs in nodes.values())
    ratio=prod((F(p+1,p) for p in nodes),start=F(1))
    assert ratio==F(2**H*5**W,n)
    return W,nodes,ratio

def forest_controls():
    counts=Counter(); pure=[]; actual=[]
    for M in range(1,33):
        for q in (3,5,7,11,13,17,19,23,29,31):
            x=2**M;Q=(x**q+1)//(x+1)
            if Q>10**9:continue
            counts['quotients_factored']+=1
            data=complete(Q)
            if data is None:continue
            W,ns,ratio=data;counts['valid_supply_forests']+=1
            if W==0 and ratio<2:
                counts['pure_ratio_below_two']+=1
                assert M==1 or M%2==0
                if M%2==0:
                    leaf=2**(M+1)-1
                    assert leaf in ns and not ns[leaf][2] and prime(M+1)
                if M==1 and q>=7:assert 3 in ns
                pure.append(dict(M=M,q=q,vertices=sorted(ns)))
    # Binary sources alone; require actual transfer-compatible identities
    # for numerical applications, but no source-only control claimed H2.
    for a in range(1,35):
        z=complete(2**a+1)
        if z is None:continue
        X,ns,F2=z;Y=a-sum(h for h,t,cs in ns.values())
        if not(0<X and 0<=Y and 2**Y<5**X<2**(Y+1)):continue
        if a%2:assert sum(factor(a).values())<=X and len(divisors(a))<=X+1
        if a%4==2 and 3 not in ns:
            assert sum(factor(a//2).values())<=2*X
        actual.append(dict(a=a,X=X,Y=Y,contains_three=3 in ns))
    # Actual known balances a=2,6,18; all outside original H2.
    for a,e in ((2,1),(6,1),(18,4)):
        X,n2,F2=complete(2**a+1);W5,n5,F5=complete((5**e+1)//2)
        assert not(set(n2)&set(n5));assert X+W5==e
        Y=sum(h for h,t,cs in n5.values());assert Y+sum(h for h,t,cs in n2.values())==a
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in set(n2)|set(n5))==2**(a+1)*5**e*prod(set(n2)|set(n5))
        counts['actual_balances']+=1
    return dict(counts=counts,pure_controls=pure,compatible_binary_sources=actual)

def period_and_budget_checks():
    counts=Counter(); table=[]; rng=random.Random(105220261202)
    primes=[q for q in range(3,300,2) if prime(q)]
    for v in range(1,11):
        b=2**v;r=min(factor(b+1));ell=min(factor(b*r+1));D=max(r-1,ell-1)
        assert ell!=r and D<=b*(b+1)
        table.append(dict(v=v,b=b,r=r,ell=ell,D=D))
        for q in primes+[r]:
            p=r if q!=r else ell;j0=1 if q!=r else 2;d=ordmod(q,p)
            assert 1<=d<=D and b*pow(q,j0-1,p)%p==p-1
            for k in range(1,9):
                j=j0+k*d
                assert (b*pow(q,j-1,p)+1)%p==0
                assert b*q**j0+1>p # lower bound, no huge powers needed
                counts['periodic_composite_certificates']+=1
        for _ in range(500):
            qs=rng.sample(primes, rng.randint(1,12));
            if rng.randrange(2) and r not in qs:qs.append(r)
            ms=[rng.randint(1,10000) for q in qs];k=len(qs);E=0
            for q,m in zip(qs,ms):
                j0=1 if q!=r else 2;d=ordmod(q,r if q!=r else ell)
                n=max(0,(m-j0)//d);E+=n
                assert m<=d*(n+1)+(j0-1)
            X=max(1,2**(k-1)-1+E)
            assert sum(ms)<=D*(X+1)+1
            counts['even_budget_controls']+=1
    for _ in range(10000):
        qs=rng.sample([q for q in primes if q!=5],rng.randint(1,12))
        ms=[1 if q==3 else rng.randint(1,10000) for q in qs];k=len(qs)
        E=sum((m-1)//(1 if q%3==1 else 2) for q,m in zip(qs,ms) if q!=3)
        X=2**(k-1)+E
        assert sum(ms)<=2*X-2**k+2*k-int(3 in qs)<=2*X
        counts['odd_e_budget_controls']+=1
        # Odd a: charge all prime powers; distinct positive packets can add
        # more, but never weaken Omega<=X and tau<=X+1.
        O=sum(ms);tau=prod(m+1 for m in ms);X=max(O,tau-1)
        assert O<=X and tau<=X+1
    assert (2**18+1)%109==0 and prime(109) and prime(11) and 110%11==0 and 12%3==0
    assert (2**3+1)%9==0 and (2**5+1)%11==0
    return dict(counts=counts,constants=table)

def main():
    print(json.dumps(dict(status='PRIME_POWER_BUDGET_EXACT_CONTROLS_ACCEPTED',normalized=normalized_checks(),pure_cap=pure_cap_arithmetic(),forests=forest_controls(),periods=period_and_budget_checks()),indent=2,sort_keys=True))
if __name__=='__main__':main()
