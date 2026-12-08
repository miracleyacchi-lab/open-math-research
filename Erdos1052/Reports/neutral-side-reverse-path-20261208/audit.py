"""Exact regression tests for rational reverse-path obstruction.
No finite test asserts any unitary perfect solution or proves the infinite theorem.
Python standard library only.
"""
import json
from math import gcd
from functools import lru_cache
from random import Random


def v2(n):
    assert n > 0
    return (n & -n).bit_length()-1


def rho(b):
    return 2 if b == 0 else 4*5**(b-1)


def step(A,B,z=0):
    assert 0<A<B and A%2 and B%2 and gcd(A,B)==1
    h=v2(A+B)
    a=(A+B)>>h
    b=B*5**z
    g=gcd(a,b)
    a//=g; b//=g
    assert 0<a<b and a%2 and b%2 and gcd(a,b)==1
    assert b%3==0 and b%9!=0
    return h,a,b


def orbit_checks():
    result=[]
    for b in range(8):
        B=3*5**b
        unseen={a for a in range(1,B,2) if gcd(a,B)==1}
        nstates=len(unseen)
        cycles=0; longest=0; max_h=0
        while unseen:
            A0=min(unseen); A=A0; hs=[]; ns=[]
            while True:
                assert A in unseen
                unseen.remove(A)
                h,A1,B1=step(A,B)
                assert B1==B
                # First return of division-by-2 on the full residue orbit.
                x=A
                for i in range(h):
                    x=(x+B*(x%2))//2
                    if i+1<h: assert x%2==0
                assert x==A1
                hs.append(h); ns.append(A)
                max_h=max(max_h,h)
                A=A1
                if A==A0: break
            assert sum(hs)==rho(b)
            assert any(h%2==0 for h in hs)
            # Rotate to an even step and scan every possible odd run.
            i=next(i for i,h in enumerate(hs) if h%2==0)
            running=0
            for h in hs[i:]+hs[:i]:
                if h%2==0:running=0
                else:running+=h;longest=max(longest,running)
            cycles+=1
        # Independently find the order by modular exponentiation.
        p=2%B; order=1
        while p!=1:p=2*p%B;order+=1
        assert order==rho(b)
        result.append(dict(b=b,B=B,odd_coprime_states=nstates,cycles=cycles,order=order,max_odd_run_height=longest,max_single_h=max_h))
    return result


def mixed_controls():
    rng=Random(1052); controls=0; checked_terminal=0
    for _ in range(5000):
        b=rng.randrange(0,10); B=3*5**b
        while True:
            A=rng.randrange(1,B,2)
            if gcd(A,B)==1:break
        w=rng.randrange(0,5); virtual=rng.randrange(0,5)
        h,A1,B1=step(A,B,w+virtual)
        T=h+rng.randrange(1,30); t=T-h
        # Build positive odd side product congruent to 5^virtual, and
        # a virtual child in the required rational residue. Labels are
        # intentionally NOT asserted prime.
        J=5**virtual+(1<<t)*rng.randrange(0,100)
        q=(A1*pow(B1,-1,1<<t))%(1<<t)+(1<<t)*rng.randrange(1,100)
        p=(1<<h)*5**w*J*q-1
        assert v2(p+1)==h
        assert (B*p-A)%(1<<T)==0
        assert (B1*q-A1)%(1<<t)==0
        assert B1<=3*5**(b+w+virtual)
        assert h<=3*b+2
        if (B1-A1)%(1<<t)==0:
            assert t<=(B1-A1).bit_length()-1<=3*(b+w+virtual)+1
            checked_terminal+=1
        controls+=1
    return dict(congruence_controls=controls,virtual_terminal_controls=checked_terminal)


def bound(K):
    return 5**K+1+(3*K*K+K)//2+3*K+2


# Exact finite state optimization for neutral-only side branches, with
# actual root and path charge budget <=K. A path may stop arbitrarily.
# Includes formal row-state h+w odd; no claims about actual prime labels.
@lru_cache(None)
def max_prefix(A,B,rem):
    h=v2(A+B)
    # Can stop before this row. Precision then <=h if h is the first
    # undetermined valuation; leaf termination separately bounded.
    best=0
    for w in range(rem+1):
        if (h+w)%2==0:continue
        _,a,b=step(A,B,w)
        best=max(best,h+max_prefix(a,b,rem-w))
    return best


def budget_checks():
    result=[]
    for K in range(0,13):
        m=max(max_prefix(1,3*5**w0,K-w0) for w0 in range(K+1))
        S=5**K+1+(3*K*K+K)//2
        assert m<=S
        result.append(dict(K=K,max_formal_prefix_height=m,analytic_height_cap=S,analytic_precision_cap=bound(K)))
    return result


if __name__=='__main__':
    print(json.dumps(dict(orbits=orbit_checks(),mixed=mixed_controls(),budgets=budget_checks(),memo_states=max_prefix.cache_info().currsize),sort_keys=True,indent=2))
