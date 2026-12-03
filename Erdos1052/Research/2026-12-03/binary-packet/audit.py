#!/usr/bin/env python3
"""Exact regression checks for the pure binary packet proofs; no infinite search."""
from fractions import Fraction as F
from math import prod
import json


def factor(n):
    assert n >= 1
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def prime(n):
    return n >= 2 and factor(n) == {n: 1}


def v(n,p):
    out = 0
    while n%p == 0:
        n //= p
        out += 1
    return out


def quotient(d,q):
    a,r = divmod(2**(d*q)+1, 2**d+1)
    assert r == 0
    return a


def forest(src):
    """Exact closure, including charge; reject ordinary repeated supply."""
    roots = factor(src)
    if any(k > 1 for p,k in roots.items() if p not in (2,5)):
        return None
    todo = [p for p in roots if p not in (2,5)]
    seen = set(todo)
    children = {}
    while todo:
        p = todo.pop()
        fs = factor(p+1)
        ch = {q for q in fs if q not in (2,5)}
        if any(fs[q] != 1 or q in seen for q in ch):
            return None
        children[p] = ch
        seen.update(ch)
        todo.extend(ch)
    H = sum(v(p+1,2) for p in seen)
    T = v(src,5) + sum(v(p+1,5) for p in seen)
    leaves = sorted(p for p in seen if not children[p])
    abundance = prod((F(p+1,p) for p in seen),start=F(1))
    assert abundance == F(2**(H+v(src,2))*5**T,src)
    return dict(vertices=sorted(seen),leaves=leaves,H=H,T=T,F=abundance)

qs = [3,5,7,11,13,17,19,23,29,31]
quotient_checks=bit_checks=gap_checks=divisor_checks=0
for d in range(1,101):
    x = F(1,2**d)
    if d >= 2:
        assert 1/(1-F(2,3)*x) < 1/(1-x+x*x)
        gap_checks += 1
    for q in qs:
        Q = quotient(d,q)
        N=d*(q-1)
        assert 2**(N-1)<Q<2**N
        assert Q == sum((-1)**i*2**(d*i) for i in range(q))
        assert F(2**N,Q) == (1+x)/(1+x**q)
        quotient_checks+=1
        if d>=2:
            J=N-d-1
            ell=2**(d+1)-1
            A=ell*2**J-Q
            assert 2**J-2**(J-d+1)<=A<2**J
            bits=[j for j in range(J) if (A>>j)&1]
            assert bits[-(d-1):] == list(range(J-d+1,J))
            s=sorted(J-j for j in bits)
            p=ell
            last=0
            for k,j in enumerate(s,1):
                p=2**(j-last)*p-1
                last=j
                if k<=d-1:
                    assert p==2**k*(ell-1)+1
            assert p==Q and last==J
            bit_checks+=1
        for r in factor(d):
            if r not in (2,q):
                Q0=quotient(d//r,q)
                assert Q0>1 and Q>Q0 and Q%Q0==0
                divisor_checks+=1

modular_cover_checks=0
for r in (11,13):
    assert {pow(2,j,r) for j in range(r-1)}==set(range(1,r))
    for residue in range(1,r):
        assert any((pow(2,j,r)*residue+1)%r==0 for j in range(r-1))
        modular_cover_checks+=1
small_controls=[4*(2**5-2)+1,2*(2**7-2)+1,2**9-1,2**11-1]
assert small_controls==[121,253,511,2047]
assert [factor(x) for x in small_controls]==[{11:2},{11:1,23:1},{7:1,73:1},{23:1,89:1}]
# Bounded modular periodicity examples, not evidence about large prime forests.
periodic_checks=0
for t in range(0,13):
    b=2**t
    for q in qs:
        rs=[r for r in factor(b+1) if r!=q]
        j0=0 if rs else 1
        r=min(rs or factor(b*q+1))
        assert r!=q and r-1<=b*(b+1)
        for k in range(1,6):
            j=j0+k*(r-1)
            assert (b*pow(q,j,r)+1)%r==0
            # q^j > r already for j>=r-1, except r=2 handled too.
            assert j>=r-1 and q>=3
            periodic_checks+=1
# Prime-power packet divisibility including 5-adic multiplicity.
packet_divisibility_checks=0
for a in range(1,301):
    b=2**v(a,2); u=a//b
    packets=[quotient(b*q**j,q) for q,m in factor(u).items() for j in range(m)]
    assert (2**a+1)%prod(packets)==0
    packet_divisibility_checks+=1
# Complete local forests, small enough for trial factorization.
local_checks=0; local_pure=[]; local_rejected=0
for d in range(1,17):
    for q in qs:
        if d*q>36: continue
        Q=quotient(d,q)
        S=forest(Q)
        local_checks+=1
        if S is None:
            local_rejected+=1
            continue
        if S['T']==0 and 1<S['F']<2:
            assert S['H']==d*(q-1)
            if d>=2:
                assert 2**(d+1)-1 in S['leaves']
                if d>=3:
                    assert len(S['leaves'])>=2 and q!=3
            local_pure.append(dict(d=d,q=q,leaves=S['leaves'],H=S['H']))
control=forest(13)
assert control['vertices']==[7,13] and control['T']==0 and control['H']==4
assert control['F']==F(16,13)
actual=[]
for a,e in [(2,1),(6,1),(18,4)]:
    S2,S5=forest(2**a+1),forest(5**e+1)
    assert S2 is not None and S5 is not None
    assert not set(S2['vertices'])&set(S5['vertices'])
    P=S2['vertices']+S5['vertices']
    n=2**a*5**e*prod(P)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2*n
    X=S2['T']; b=2**v(a,2); u=a//b; fs=factor(u)
    omega=len(fs); Omega=sum(fs.values()); m3=fs.get(3,0)
    assert omega<=X+1 and Omega<=X+1+b*(b+1)*(2*X+1)
    assert m3+omega-int(m3>0)<=X+1
    if b>=4: assert m3<=X
    if b==1: assert Omega<=X+1
    actual.append(dict(a=a,e=e,X=X,n=n,omega=omega,Omega=Omega))
print(json.dumps(dict(status='BINARY_PACKET_EXACT_CONTROLS_PASSED',quotient_checks=quotient_checks,
    affine_bit_checks=bit_checks,geometric_gap_checks=gap_checks,cyclotomic_divisor_checks=divisor_checks,
    modular_cover_checks=modular_cover_checks,small_composite_controls=len(small_controls),
    periodicity_checks=periodic_checks,packet_divisibility_checks=packet_divisibility_checks,
    local_forests_examined=local_checks,local_forests_rejected=local_rejected,
    local_pure_examples=local_pure,known_actual_balances=actual,
    pure_13_to_7_control=True,lean_kernel_verified=False,original_H2_proved=False),indent=2))
