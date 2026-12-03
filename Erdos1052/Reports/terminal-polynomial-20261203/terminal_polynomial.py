"""Exact terminal suffix solver for the five-source frontier.
All labels in old are distinct ordinary primes in intended application.
q0>1, q0 coprime to 5; E>0. None means retained/true root.
Old-parent indices refer to new vertices; new-parent indices strictly increase.
Evaluation at zero is formal, not a prime forest. No numerical cutoff on w.
"""
from itertools import product
from math import prod


def valuation5(n):
    assert n != 0
    n=abs(n); j=0
    while n % 5 == 0:
        n//=5; j+=1
    return j


def power5(n):
    if n<1:return None
    j=valuation5(n)
    return j if n==5**j else None


def labels_and_roots(old, oldpar, par, h, U):
    k=len(h)
    assert len(par)==len(U)==k and len(old)==len(oldpar)
    child=[1]*k; roots=1; vals=[]
    for p,j in zip(old,oldpar):
        if j is None:roots*=p
        else:child[j]*=p
    for i,j in enumerate(par):
        p=2**h[i]*U[i]*child[i]-1; vals.append(p)
        if j is None:roots*=p
        else:
            assert i<j<k
            child[j]*=p
    return vals,roots


def solve_topology(q0,E,old,oldpar,par,h,parities=None,stats=None):
    """Return every nonnegative w-tuple satisfying exact terminal identity.
    parities[i] is None (unrestricted), 0 or 1 (w parity). No prime claim.
    Use increasing (w_i,i) order to avoid duplicate permutations.
    """
    assert q0>1 and q0%5 and E>=1
    k=len(h); base=5**E
    if parities is None:parities=[None]*k
    U=[0]*k; ws=[None]*k; out=[]
    if stats is None:stats={}
    def inc(key):stats[key]=stats.get(key,0)+1
    def f():return q0*labels_and_roots(old,oldpar,par,h,U)[1]-base*prod(U)-1
    def rec(rem,last):
        inc('nodes')
        if not rem:
            if f()==0:out.append(tuple(ws))
            return
        c=f();assert c!=0 and c%q0==q0-1
        if len(rem)==1:
            inc('linear_solves');i=rem[0]; U[i]=1; a=f()-c;U[i]=0
            if a==0 or (-c)%a:return
            w=power5((-c)//a)
            if w is None or (w,i)<last or parities[i] not in (None,w%2):return
            U[i]=5**w;ws[i]=w
            assert f()==0
            out.append(tuple(ws));U[i]=0;ws[i]=None
            return
        cap=valuation5(c)
        inc('valuation_steps')
        for i in rem:
            for w in range(last[0],cap+1):
                if (w,i)<last or parities[i] not in (None,w%2):continue
                U[i]=5**w;ws[i]=w
                rec(tuple(j for j in rem if j!=i),(w,i))
                U[i]=0;ws[i]=None
    rec(tuple(range(k)),(0,-1))
    assert len(out)==len(set(out))
    return sorted(out)


def two_vertex(q0,E,A,B,K,h1,chain):
    """Specialized exact two-vertex solver, no parity/order filters."""
    delta=q0*2**(h1+1)*A*B*K-5**E
    L=q0*K*2**h1*A; M=2*q0*K*B
    ans=set()
    if chain:
        c=q0*K+1
        for v in range(valuation5(c)+1):
            z=c//5**v+M
            if delta and z%delta==0:
                u=power5(z//delta)
                if u is not None:ans.add((u,v))
        # delta==0 cannot occur when q0 coprime 5 and 2^(h1+1) divides N.
        assert delta!=0
    else:
        c=q0*K-1
        for w in range(valuation5(c)+1):
            z=5**w
            for first in (True,False):
                a=delta*z-(M if first else L)
                b=(L if first else M)*z-c
                if a and b%a==0:
                    t=power5(b//a)
                    if t is not None and t>=w:ans.add((w,t) if first else (t,w))
                # If a=0, b>0 since L,M>c; never an arbitrary family.
                if not a:assert b>0
    return sorted(ans)
