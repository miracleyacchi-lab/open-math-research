"""Integer regression for first-fork simultaneous signature obstruction.
No search over H2 solutions; formal rational states are not prime labels.
"""
from functools import lru_cache
from math import gcd, isqrt
from random import Random
import json


def v2(x):
    x=abs(x)
    assert x
    return (x & -x).bit_length()-1


def ell(A,B):
    assert 0<A<B and A%2 and B%2 and gcd(A,B)==1
    return max(v2(B-A),v2(B+A))


def step(A,B,w):
    h=v2(A+B)
    a=(A+B)>>h
    b=B*5**w
    g=gcd(a,b)
    a//=g; b//=g
    assert 0<a<b and a%2 and b%2 and gcd(a,b)==1
    assert b%3==0 and b%9!=0
    return h,a,b


@lru_cache(None)
def cost(A,B,rem):
    # Maximum of sum of heights plus ell at the final rational state.
    best=ell(A,B)
    h=v2(A+B)
    for w in range(rem+1):
        if (h+w)%2==0: continue
        _,a,b=step(A,B,w)
        best=max(best,h+cost(a,b,rem-w))
    return best


def max_height(A,B,rem):
    # Separate iterative traversal with state dominance, not recursive cost.
    states={(A,B,rem):0}
    stack=[(A,B,rem,0)]
    ans=0
    while stack:
        a,b,r,s=stack.pop()
        if states[a,b,r]!=s: continue
        ans=max(ans,s+ell(a,b))
        h=v2(a+b)
        for w in range(r+1):
            if (h+w)%2==0: continue
            _,aa,bb=step(a,b,w)
            key=aa,bb,r-w
            if s+h>states.get(key,-1):
                states[key]=s+h
                stack.append((*key,s+h))
    return ans,len(states)


def budgets():
    rows=[]
    for K in range(13):
        C=max(cost(1,3*5**w,K-w) for w in range(K+1))
        independent=[max_height(1,3*5**w,K-w) for w in range(K+1)]
        assert C==max(x for x,n in independent)
        H=5**K+1+(3*K*K+K)//2
        L=(6*5**K-1).bit_length()
        assert C<=H+L-1
        cap=max(3,2*C,2*K.bit_length())
        assert (1<<(cap//2))>=K+1 if cap%2==0 else (1<<(cap//2))>=K
        # Stronger exact threshold: if T>C, the lower bound on d is
        # 1+2**(T-C). Distinct pure leaves require H0>=m(m+2).
        def reject(k):
            if k+1<=C:return False
            d=1+(1<<(k+1-C));m=max(0,d-K)
            return m*(m+2)>(1<<k)+1
        # All k>=cap excluded by the analytic proof, so inspect only
        # the preceding finite interval for the exact last permitted k.
        assert reject(cap)
        permitted=[k for k in range(3,cap) if not reject(k)]
        rows.append(dict(K=K,C=C,analytic_cap_k=cap-1,last_permitted_k=max(permitted,default=2),independent_states=sum(n for x,n in independent)))
    return rows


def congruences():
    rng=Random(1052)
    tests=0;forks=0;tradeoffs=0;parity=0
    for _ in range(10000):
        b=rng.randrange(5);B=3*5**b
        while True:
            A=rng.randrange(1,B,2)
            if gcd(A,B)==1:break
        t=rng.randrange(2,14);m=rng.randrange(1,500)
        mod=1<<t;R=A*pow(B,-1,mod)%mod
        signed=pow(R,m,mod) in (1,mod-1)
        assert signed==(m%(1<<max(0,t-ell(A,B)))==0)
        tests+=1
        # Build synthetic child residues satisfying the signed-neutral
        # fork identity. They need not be primes or distinct.
        m=(1<<max(0,t-ell(A,B)))*rng.randrange(1,4);d=m+1
        if d<=128:
            target=pow(R,m,mod)
            assert target in (1,mod-1)
            q=[R]*d
            if target==mod-1:q[0]=(-R)%mod
            product=1
            for x in q:product=product*x%mod
            assert product==R
            for x in q:assert product*pow(x,-1,mod)%mod in (1,mod-1)
            forks+=1
        # General nonnegative virtual shift v: arithmetic controls
        # constructed from R**m whenever possible at small modulus.
        t0=rng.randrange(3,10);M=1<<t0;m0=rng.randrange(1,80)
        x=pow(A*pow(B,-1,M)%M,m0,M)
        eps=1 if x%4==1 else -1
        x=eps*x%M; y=1;V=0
        while y!=x:y=y*5%M;V+=1
        assert V<(1<<(t0-2))
        n=abs(A**m0-eps*5**V*B**m0)
        assert n>0 and n%M==0
        assert t0<=n.bit_length()-1
        if V:assert v2(V)==ell(A,B)-2+v2(m0)
        else:assert ell(A,B)+v2(m0)>=t0
        tradeoffs+=1
        # If R=1/3, all uncharged children need the negative sign.
        # Then their residues 1 mod4 cannot multiply to 1/3 mod4.
        if A==1 and B==3:
            assert v2(A+B)==2 and v2(B-A)==1
            assert ((-A)*pow(B,-1,4))%4==1 and A*pow(B,-1,4)%4==3
            parity+=1
    return dict(signed_order_checks=tests,synthetic_fork_checks=forks,virtual_shift_checks=tradeoffs,zero_charge_parity_checks=parity)


if __name__=='__main__':
    print(json.dumps(dict(budgets=budgets(),memo_states=cost.cache_info().currsize,congruences=congruences()),sort_keys=True,indent=2))
