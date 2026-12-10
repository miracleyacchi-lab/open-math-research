#!/usr/bin/env python3
"""Exact arithmetic regressions only; no claim of proof by sampling."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import prod, isqrt
import json
import random


def factor(n):
    out = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] += 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] += 1
    return out


def isprime(n):
    return n >= 2 and not any(n % d == 0 for d in range(2, isqrt(n)+1))


def abund(xs):
    return prod((F(x+1, x) for x in xs), start=F(1))


def capacity_check(rows, universe, cuts, rng, counters, kind):
    # rows: pairs of smooth labels and their distinct split factors.
    assert len({s for s, _ in rows}) == len(rows)
    N = Counter(q for _, f in rows for q in f)
    assert set(N) <= set(universe)
    for B in cuts:
        for G in [set(universe), set(universe[::2]), set(universe[1::2]),
                  {q for q in universe if rng.randrange(2)}]:
            good = {q for q in G if q > B}
            for r in range(1, min(6, len(good))+1):
                selected = [(s, sorted(f & good)) for s, f in rows if len(f & good) >= r]
                lhs = sum((F(1, s-1) for s, _ in selected), F(0))
                rhs = sum((F(N[q], r*q**r) for q in good), F(0))
                assert lhs <= rhs
                counters[kind+'_profiles'] += 1
                counters[kind+'_nonempty'] += bool(selected)
                # Two independent choices: smallest r and largest r factors.
                for which in (0, 1):
                    used = Counter()
                    b = F(0)
                    for s, f in selected:
                        qs = f[:r] if which == 0 else f[-r:]
                        P = prod(qs)
                        assert s-1 >= P
                        amp = sum((F(1, r*q**r) for q in qs), F(0))
                        assert F(1, s-1) <= F(1, P) <= amp
                        used.update(qs)
                        b += amp
                        counters['selected_leaf_AMGM'] += 1
                    assert all(used[q] <= N[q] for q in used)
                    assert lhs <= b <= rhs
                    # An exact incidence-side check by a second summation order.
                    assert b == sum((F(used[q], r*q**r) for q in used), F(0))
                    counters['incidence_reorder'] += 1


def known_checks(counters, rng):
    cases = [
        {2:1,3:1}, {2:2,3:1,5:1}, {2:1,3:2,5:1},
        {2:6,3:1,5:1,7:1,13:1},
        {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1},
    ]
    lam = F(2)-F(1,2**35)
    for es in cases:
        comp = {p:p**e for p,e in es.items()}
        fs = {p:factor(x+1) for p,x in comp.items()}
        assert prod(x+1 for x in comp.values()) == 2*prod(comp.values())
        for q,e in es.items():
            assert sum(f[q] for f in fs.values()) == e+(q==2)
            counters['actual_valuation_rows'] += 1
        S = {q for q in es if q!=2 and sum(q in f for f in fs.values())>=2}
        U = {p for p in es if p!=2 and p not in S}
        children = {p: sorted(q for q in U if q in fs[p]) for p in U}
        parent = {}
        for p, kids in children.items():
            for q in kids:
                assert fs[p][q] == es[q]
                assert comp[p]-1 >= 2*(comp[q]-1)
                assert q not in parent
                parent[q]=p
        L = [p for p in U if not children[p]]
        assert all(set(fs[p]) <= {2}|S for p in L)
        rows = [(comp[p], set(fs[p])&S) for p in L if es[p]==1]
        N = Counter(q for _,f in rows for q in f)
        for q in S:
            assert N[q] <= es[q]
            counters['actual_split_capacity']+=1
        capacity_check(rows, sorted(S), [2,3,5,7], rng, counters, 'actual')
        # Selected leaf-started paths and actual high tail.
        selected_parent = {kids[0]:p for p,kids in children.items() if kids}
        paths = []
        for p in L:
            path = []
            while True:
                path.append(comp[p])
                if p not in selected_parent:
                    break
                p = selected_parent[p]
            paths.append(path)
        assert sorted(x for path in paths for x in path)==sorted(comp[p] for p in U)
        for path in paths:
            assert sum((F(1,x) for x in path),F(0))<=F(2,path[0]-1)
            counters['actual_path_bounds']+=1
        for H in (3,4,8,16,32,64,128,256,1024):
            for b in (H,2*H):
                M=b*b
                tail=sum((F(1,x) for p,x in comp.items() if p!=2 and x>M),F(0))
                bound=F(2*H,M-1)+2*sum((F(1,comp[p]-1) for p in L if comp[p]>H),F(0))+F(2,b)
                assert tail<=bound
                counters['actual_tail_bounds']+=1
        # Verify the pure-prefix mechanism on actual small cutoffs, including split roots.
        for M in sorted({2,3,4,5,6,8,16,32,64,128,256,512,1024,*comp.values()}):
            pref={p for p,x in comp.items() if p!=2 and x<=M}
            if any(set(fs[p])&S for p in pref):
                continue
            incoming=Counter()
            for p in pref:
                for q,e in fs[p].items():
                    if q==2:continue
                    assert q in pref and q not in S and es[q]==e and comp[q]<comp[p]
                    incoming[q]+=1
            assert all(k==1 for k in incoming.values())
            assert abund(comp[p] for p in pref)<lam
            counters['actual_pure_prefixes']+=1
        counters['actual_UPN']+=1


def prime_local_checks(counters, rng):
    qs=[3,5,7,11,13,17]
    rows=[]
    # Exact primality, local smooth leaves only; not full UPNs.
    for r in range(1,4):
        for comb in combinations(qs,r):
            P=prod(comb)
            for h in range(1,7):
                s=2**h*P-1
                if s not in qs and isprime(s):
                    rows.append((s,set(comb)))
    assert len({s for s,_ in rows})==len(rows)
    counters['local_genuine_prime_leaves']=len(rows)
    capacity_check(rows,qs,[2,3,5,7,11,13],rng,counters,'local_prime')


def synthetic_checks(counters,rng):
    qs=[3,5,7,11,13,17,19,23,29,31,37,41]
    for _ in range(160):
        rows={}
        for i in range(rng.randint(8,35)):
            comb=set(rng.sample(qs,rng.randint(0,7)))
            P=prod(q**rng.randint(1,2) for q in comb)
            s=2**rng.randint(2,14)*P-1
            rows[s]=comb
        capacity_check(sorted(rows.items()),qs,[2,7,17,31],rng,counters,'synthetic')
    # Integer cutoffs and margin controls from Sections 2 and 4.
    lam=F(2)-F(1,2**35)
    for a in range(37,151):
        gap=F(2*2**a,2**a+1)-lam
        assert gap>=F(1,2**36)
        assert gap>F(1,2**40)
        counters['pure_gap_margin']+=1
    assert F(1,2**45)+2*3*F(1,2**45)+F(1,2**45)==F(1,2**42)
    for k in range(1,9):
        for C in (1,2,10,100,10000):
            B=max(2,(C*2**45+k)//(k+1))
            assert F(C,(k+1)*B)<=F(1,2**45)
            for q in (B+1,B+3,2*B+1):
                assert F(1,q**(k+1))<=F(1,B*q**k)
                counters['moment_cutoffs']+=1
    # Geometric Rankin constant <6 verified from sqrt2<1.5 and sqrt5>2.
    # For M>=2, low tail <=18/sqrt(M), high tail <=24/sqrt(M), <=64/sqrt(M).
    for M in range(2,204,2):
        assert 144*(M+1)<=324*M
        counters['rankin_margin']+=1


def two_arm_checks(counters,rng):
    # Combinatorial models only; labels are vertex indices, not necessarily primes.
    for _ in range(600):
        n=rng.randint(8,24)
        parent={i:rng.randrange(i+1,n) for i in range(n-1) if rng.randrange(5)}
        kids=Counter(parent.values())
        leaves=[i for i in range(n) if kids[i]==0]
        bad={i for i in range(n) if kids[i]==1 and rng.randrange(3)}
        chains=[]
        for i in range(n):
            c=[i]
            while c[-1] in parent:c.append(parent[c[-1]])
            chains.append(c)
        ancestors=[set(c) for c in chains]
        for x,y in combinations(leaves,2):
            for p in range(1,len(chains[x])+1):
                A=chains[x][:p]
                for q in range(1,len(chains[y])+1):
                    B=chains[y][:q]
                    if any(u in ancestors[v] or v in ancestors[u] for u in A for v in B):continue
                    for J in (1,2):
                        if len(set(A)&bad)>=J and len(set(B)&bad)>=J:
                            for c in chains:
                                assert len(bad-set(c))>=J
                            counters['incomparable_arm_controls']+=1
        counters['synthetic_forests']+=1


def main():
    rng=random.Random(1052)
    counters=Counter()
    known_checks(counters,rng)
    prime_local_checks(counters,rng)
    synthetic_checks(counters,rng)
    two_arm_checks(counters,rng)
    print(json.dumps(counters,sort_keys=True))
    print('PASS: exact arithmetic and structural regressions; not Lean or proof of an open target.')

if __name__=='__main__': main()
