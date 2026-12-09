#!/usr/bin/env python3
"""Exact regressions for the two-root switch lemma. Finite tests are not its proof."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, isqrt
from collections import Counter
from random import Random

B, L, E = F(131,1000), F(83,250), F(13,100)
N0 = 4000

def vp(n,p):
    assert n>0
    k=0
    while n%p==0: n//=p; k+=1
    return k

def prime(n):
    if n<2: return False
    if n%2==0: return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))

def env(d,k,D=1):
    if d<1: return False
    # Exact envelope d^100 <= D^100 * 2^(13*k).
    return d**100 <= D**100 << (13*k)

def constant_checks():
    assert E+F(1,1000)==B
    margins=[
        N0*(1-B)-1, # defect less than Q/2
        N0*(1-2*B)-3, # h<k
        N0*(1-B-B/(1-B))-3, # pure-leaf exclusion
        N0*(1-max(2*B+L,3*B-B*B+(2-B)*L,B+B/(1-B)+2*L))-2,
        N0*(F(57,100)*(1-L)-(1-L*(2-B)))-L,
        N0*(F(16,100)-(1-L*(3-B-L)))-L,
        N0*(1-L-B/(1-B))-1, # upper multiplier cap
        N0*(F(167,100)-(2-L))-1,
        N0*((1+F(299,1000))*(1-B)-(1-L)-F(45,100))-(1-B),
        N0*(F(299,1000)*(1-B*(2-L))-B*(2-L))-B,
        F(45,100)*(1-B)-F(167,100)*B,
        F(299,1000)-F(16,100), F(45,100)-F(16,100),
    ]
    assert 3**1000 < 4**869 and 2**1000 < 4**869
    assert min(margins)>0
    assert 2*30**5*32*2 < 10**10
    return len(margins)+3

def local_controls():
    rng=Random(105220261209); c=Counter()
    for _ in range(6000):
        C,q,r=(2*rng.randrange(1,100)+1 for _ in range(3))
        Q=C*q*r;k=Q.bit_length()-1;d=Q-(1<<k)
        h,j=rng.randrange(1,11),rng.randrange(1,11);H,J=1<<h,1<<j
        A=C*r;P=H*q-1;Q1=A*P;d1=Q1-(1<<(k+h))
        Q2=C*P*(J*r-1);d2=Q2-(1<<(k+h+j))
        assert d1==H*d-A and d2==H*J*d-C*(H*q+J*r-1)
        assert (d2-C)%min(H,J)==0;c['two_step_congruences']+=1
        if d1>0 and h<=k:
            z=d*q-(1<<(k-h))
            assert H*z==d+d1*q and z*A==d*d+d1*(1<<(k-h))
            assert z>=1 and Q<=d*d*q+d*d1*q*q
            c['positive_cofactor_identities']+=1
        if 0<d2<min(H,J) and C<min(H,J):
            assert d2==C==1 and Q2==(1<<(k+h+j))+1
            c['exact_return_controls']+=1
    # The equality case is arithmetically possible without primality.
    C,q,r,k,H,J=1,3,745,11,4,4
    d=C*q*r-(1<<k);d1=H*d-C*r;d2=J*d1-C*(H*q-1)
    assert (d,d1,d2)==(187,3,1)
    assert H*q-1==11 and J*r-1==2979 and not prime(2979)
    c['composite_return_fixture']+=1
    for k in range(1,100):
        for p in range(3,1000,2):
            if prime(p) and (pow(2,k,p)+1)%p==0:
                if k%2==0: assert p%4==1
                c['prime_source_parity_checks']+=1
        if k%2: assert (pow(2,k,3)+1)%3==0
    for h in range(2,25):
        ell=(1<<h)-1
        for k in range(1,100):
            residue=(-pow(2,k,ell))%ell
            assert residue>=(ell-1)//2
            c['leaf_residue_controls']+=1
    return c

def large_controls():
    c=Counter()
    for k in (4000,4001,4800,6000):
        for A in (3,5,7,9,15,21,25,35,101,105):
            d=(-pow(2,k,A))%A
            if d%2==0:d+=A
            Q=(1<<k)+d;q=Q//A
            assert Q==A*q and q%2 and env(d,k)
            h=max(1,(A//d).bit_length());H=1<<h
            d1=H*d-A;Q1=A*(H*q-1);k1=k+h
            assert d1==Q1-(1<<k1) and env(d1,k1)
            # q>Q^L, compared using a coarse bit bound, with no float.
            assert 250*(q.bit_length()-1)>83*Q.bit_length()
            c['large_low_defect_unary_controls']+=1
            # Try every odd divisor r of A >1 as a competing root.
            for r in range(3,A+1,2):
                if A%r: continue
                A2=Q1//r
                j=max(1,(A2//d1).bit_length());J=1<<j
                d2=J*d1-A2
                assert d2>0
                assert (d2-A//r)%min(H,J)==0
                assert not env(d2,k1+j)
                c['large_competing_root_rejections']+=1
            hleaf=max(2,(Q//d).bit_length())
            dl=(1<<hleaf)*d-Q
            if dl>0:
                assert not env(dl,k+hleaf)
                c['large_leaf_rejections']+=1
    for t in (801,1000,1200):
        k=5*t;Q=(1<<k)+1;q=(1<<t)+1;A=Q//q
        assert Q==q*A and env(1,k)
        h=A.bit_length();d1=(1<<h)-A
        assert d1>0 and not env(d1,k+h)
        c['large_small_root_rejections']+=1
    return c

def actual_controls():
    c=Counter()
    for a,e,ordinary in [(2,1,{3}),(6,1,{3,7,13}),(18,4,{3,7,11,13,19,37,79,109,157,313})]:
        P=set(ordinary)
        assert ((1<<a)+1)*(5**e+1)*prod(p+1 for p in P)==(1<<(a+1))*5**e*prod(P)
        src=(1<<a)+1
        roots={p for p in P if src%p==0}
        ch={p:{q for q in P if (p+1)%q==0} for p in P}
        D2=set(roots);todo=list(roots)
        while todo:
            p=todo.pop()
            for q in ch[p]-D2:D2.add(q);todo.append(q)
        Y=sum(vp(p+1,2) for p in P-D2)
        X=vp(src,5)+sum(vp(p+1,5) for p in D2)
        def rec(S,R,K,k,d):
            c['actual_prefix_occurrences']+=1
            assert d==5**K*prod(R)-(1<<k)>0
            if S==D2:
                assert k==a and d==1;c['actual_terminal_orders']+=1;return
            for p in D2-S:
                if not ch[p]<=R:continue
                h,w=vp(p+1,2),vp(p+1,5)
                assert p+1==(1<<h)*5**w*prod(ch[p])
                A=5**(K-w)*prod(R-ch[p]);d1=(1<<h)*d-A
                rec(S|{p},(R-ch[p])|{p},K-w,k+h,d1)
        rec(set(),set(),X,Y,5**X-(1<<Y))
        c['known_E_outside_H2']+=1
    for X in range(1,2001):
        Y=(5**X).bit_length()-1
        assert 2*X<=Y<3*X
        assert 0<5**X-(1<<Y)<(1<<Y)
        c['initial_state_controls']+=1
    return c

def tiny_search(X,D):
    Y=(5**X).bit_length()-1;d0=5**X-(1<<Y)
    if not env(d0,Y,D):return (0,Y)
    stack=[(frozenset(),frozenset(),X,Y,d0)];count=0;maxk=Y
    dd=(D-1).bit_length()
    while stack:
        S,R,K,k,d=stack.pop();count+=1;maxk=max(maxk,k)
        assert count<=10000, 'regression resource guard (not a proof cutoff)'
        R0=sorted(R)
        for size in range(len(R0)+1):
            for roots in combinations(R0,size):
                J=prod(roots)
                for w in range(K+1):
                    A=5**(K-w)*prod(R)//J
                    cap=max((2*A).bit_length(),(13*k+100*(dd+1))//87)
                    for h in range(1,cap+1):
                        d1=(1<<h)*d-A
                        if not env(d1,k+h,D):continue
                        p=(1<<h)*5**w*J-1
                        assert p<10**8, 'regression resource guard (not a proof cutoff)'
                        if p in S or p in (2,5) or not prime(p):continue
                        stack.append((S|{p},(R-set(roots))|{p},K-w,k+h,d1))
    return count,maxk

if __name__=='__main__':
    out=local_controls()+large_controls()+actual_controls()
    out['exact_constant_checks']=constant_checks()
    for key,value in sorted(out.items()):print(key,value)
    for X,D in [(1,1),(1,2),(1,3),(2,1),(2,2),(3,1)]:
        print('tiny_complete_search',X,D,*tiny_search(X,D))
    print('PASS')
