#!/usr/bin/env python3
"""Exact regressions for the checkpoint theorem. No finite test proves termination.
The Matveev inequality itself is an external theorem, not numerically tested here.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod, isqrt
from random import Random
from collections import Counter


def ceil_log2(n):
    assert n >= 1
    return (n - 1).bit_length()


def factor(n):
    ans = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            ans[p] = ans.get(p,0)+1
            n //= p
        p += 1
    if n > 1:
        ans[n] = ans.get(n,0)+1
    return ans


def prime(n):
    return n >= 2 and all(n % p for p in range(2,isqrt(n)+1))


def closed_forest(source, special):
    f = factor(source)
    for q in special:
        f.pop(q,None)
    assert all(e==1 for e in f.values())
    root = tuple(sorted(f))
    todo = list(root)
    rows = {}
    while todo:
        p = todo.pop()
        assert p not in rows and prime(p) and p not in special
        f = factor(p+1)
        h,w = f.pop(2,0),f.pop(5,0)
        assert h>=1 and all(e==1 for e in f.values())
        ch = tuple(sorted(f))
        rows[p]=(h,w,ch)
        todo.extend(ch)
    return root,rows


def state(S,rows,X,Y):
    assert all(set(rows[p][2])<=S for p in S)
    h=sum(rows[p][0] for p in S); w=sum(rows[p][1] for p in S)
    roots=S-set(q for p in S for q in rows[p][2]); k=Y+h
    assert w<=X
    R=prod(roots); Q=5**(X-w)*R
    d=Q-2**k
    abundance=prod((F(p+1,p) for p in S),start=F(1))
    T=F(5**X,2**Y)
    assert abundance==F(2**h*5**w,R)
    assert F(d,2**k)==T/abundance-1
    assert 1<T<2 and d>0 and d%2
    return k,d,F(d,2**k)


def good(s,D):
    k,d,_=s
    return d**20 <= D**20 * 2**(3*k)


def cap(k,m,D):
    C=ceil_log2(4*max(1,m))
    b=2**m*(k+C)-C
    return (20*(b+ceil_log2(2*D)))//17


def check_jump(S,U,rows,X,Y,D,c):
    # Independently sort all newly added labels: every child is smaller.
    S=set(S); U=set(U); new=sorted(U-S); m=len(new)
    assert S<=U
    first=state(S,rows,X,Y); end=state(U,rows,X,Y)
    assert good(end,D)
    c['good_checkpoint_pairs']+=1
    if m==0:
        assert first==end
        return
    C=ceil_log2(4*m); b=first[0]; d0=ceil_log2(2*D)
    assert end[0]<=cap(first[0],m,D)
    for i,p in enumerate(new):
        ki,di,gi=state(S,rows,X,Y)
        gf=end[2]
        assert gi>=F(1,2**ki) and gi>gf
        assert gi-gf<=2*sum((F(1,q+1) for q in new[i:]),F(0))<=F(2*m,p+1)
        assert all(q in S for q in rows[p][2])
        if 17*end[0]>20*(ki+d0):
            assert gf<F(1,2**(ki+1))
            assert p+1<4*m*2**ki
            assert rows[p][0]<=ki+C
            c['forced_next_height']+=1
        S.add(p); c['sorted_transition_tail']+=1
        b=2*b+C
    assert S==U
    assert end[0]*17<=20*(b+d0)


def orders(rows,S=frozenset()):
    if len(S)==len(rows):
        yield ()
        return
    for p in sorted(rows.keys()-S):
        if set(rows[p][2])<=S:
            for tail in orders(rows,S|{p}):
                yield (p,)+tail


def known(c):
    for a,e in [(2,1),(6,1),(18,4)]:
        _,B=closed_forest(2**a+1,{2,5})
        _,V=closed_forest(5**e+1,{2,5})
        assert not(set(B)&set(V))
        P=set(B)|set(V)
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
        X=e-sum(w for h,w,ch in V.values()); Y=sum(h for h,w,ch in V.values())
        assert 2*X<=Y<3*X
        assert 2**Y<5**X<2**(Y+1)
        print('known E',a,e,'X,Y',X,Y,'ordinary_binary_rows',len(B))
        Ds=(1,2,4,16,256,1024)
        mins={D:len(B)+2 for D in Ds}; num=0
        for order in orders(B):
            num+=1; c['known_orders']+=1
            Pfx=[set(order[:i]) for i in range(len(order)+1)]
            states=[state(S,B,X,Y) for S in Pfx]
            assert states[-1][:2]==(a,1)
            c['known_prefix_occurrences']+=len(states)
            for D in Ds:
                gs=[good(s,D) for s in states]
                assert gs[-1]
                mins[D]=min(mins[D],gs.count(False))
                first=gs.index(True); assert first<=gs.count(False)
                c['first_good_controls']+=1
                for j in range(len(states)):
                    if gs[j]:
                        for i in range(j+1):
                            check_jump(Pfx[i],Pfx[j],B,X,Y,D,c)
                            if gs[i] and any(not t for t in gs[i+1:j]):
                                c['known_bad_excursions']+=1
        print('orders',num,'minimum_bad_prefix_counts',mins)


def synthetic(c):
    # Relaxed integer labels, not prime witnesses. Exact forest and positive gap
    # retained. Include huge dyadic rows and a range of D values.
    rng=Random(202612091052)
    for _ in range(700):
        X=rng.randrange(1,12); Y=(5**X).bit_length()-1
        rows={}; roots=set(); order=[]; spent=0
        for _ in range(rng.randrange(1,9)):
            for attempt in range(35):
                ch=tuple(sorted(rng.sample(sorted(roots),rng.randrange(min(3,len(roots))+1))))
                h=rng.choice((1,2,3,4,5,rng.randrange(1,51))); w=rng.randrange(min(2,X-spent)+1)
                p=2**h*5**w*prod(ch)-1
                if p<=1 or p in rows or p==5: continue
                rr=(roots-set(ch))|{p}
                k=Y+sum(rows[q][0] for q in order)+h
                if 5**(X-spent-w)*prod(rr)<=2**k: continue
                rows[p]=(h,w,ch); roots=rr; order.append(p); spent+=w
                break
            else: break
        Pfx=[set(order[:i]) for i in range(len(order)+1)]
        states=[state(S,rows,X,Y) for S in Pfx]
        c['synthetic_histories']+=1
        for j,s in enumerate(states):
            # Exact powers of two as envelope constants, including deliberately
            # enormous synthetic D. Not an assumption about actual H2.
            k,d,_=s
            for D in (1,4,16,256,2**(k//2),2**k):
                if not good(s,D): continue
                i=rng.randrange(j+1)
                check_jump(Pfx[i],Pfx[j],rows,X,Y,D,c)
                if any(not good(t,D) for t in states[i+1:j]):
                    c['synthetic_bad_excursions']+=1


def constants(c):
    # t=3 Matveev prefactor <10^12 with A1=2,A2=1,
    # t=2 and F=1 handled separately. sqrt(3)<2; sqrt(2)<2.
    assert F(14,10)*30**6*3**4*2*2 < 10**12
    assert F(14,10)*30**5*2**4*2*2 < 10**12
    assert F(17,10)>1
    for D in range(1,400):
        assert ceil_log2(2*D)<=D; c['integer_D_controls']+=1
    for J in range(10):
        r=2*(J+1); CJ=ceil_log2(4*max(1,J))
        L0=2*10**12*(2+6*r); M0=1+L0+CJ; A=L0*M0**J
        for X in (1,2,3,10,100,10**4,10**20,2**300):
            L=2*10**12*(1+ceil_log2(3*X)); M=1+L+CJ
            # Integer power version of L<=L0 X^(1/r), M<=M0 X^(1/r).
            assert L**r<=L0**r*X and M**r<=M0**r*X
            assert (L*M**J)**2<=A*A*X
            c['analytic_majorant_arithmetic']+=1
        for D in (1,2,17,10**9):
            X=max(2*D,4*A*A)
            L=2*10**12*(1+ceil_log2(3*X)); M=1+L+CJ
            assert 10*(ceil_log2(2*D)+L*M**J)<17*X
            c['explicit_X_thresholds']+=1

if __name__=='__main__':
    c=Counter({'known_bad_excursions':0,'synthetic_bad_excursions':0}); constants(c); known(c); synthetic(c)
    print(dict(sorted(c.items())))
    print('PASS')
