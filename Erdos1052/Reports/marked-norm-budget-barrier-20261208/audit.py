#!/usr/bin/env python3
"""Exact regression for marked norms, source rank, and one-mark scales.

This implementation uses only the Python standard library. The independent
norm and budget checkers do not import this file. All finite controls are
supplementary to PROOF.md; no new H2 witness or uniform bound is asserted.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod
import json


C = Counter()


@lru_cache(None)
def factor(n):
    out = []
    p = 2
    while p * p <= n:
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        if k:
            out.append((p, k))
        p = 3 if p == 2 else p + 2
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def divisors(n):
    ans = [1]
    for p, k in factor(n):
        ans = [x * p**j for x in ans for j in range(k + 1)]
    return sorted(ans)


def ceil_log(b, v):
    k, x = 0, 1
    while x < v:
        k, x = k + 1, x * b
    return k


def signed_source(n):
    u = n
    while u % 2 == 0:
        u //= 2
    ps = [p for p, _ in factor(u)]
    rad = prod(ps)
    terms = []
    for mask in range(1 << len(ps)):
        t = prod(p for i, p in enumerate(ps) if mask >> i & 1)
        terms.append((n // t, -1 if mask.bit_count() % 2 else 1))
    return terms, rad, n // rad


def packet_value(b, n):
    terms, _, _ = signed_source(n)
    numerator = prod(b**e + 1 for e, s in terms if s > 0)
    denominator = prod(b**e + 1 for e, s in terms if s < 0)
    assert numerator % denominator == 0
    return numerator // denominator


def forest(b, q):
    """Full ordinary closure, rejecting repeated ordinary supply."""
    gamma = 7 - b
    ff = dict(factor(q))
    if b in ff:
        return None
    direct = ff.get(gamma, 0)
    roots = [p for p in ff if p not in (2, 5)]
    counts = Counter({p: ff[p] for p in roots})
    rows = {}
    todo = list(roots)
    while todo:
        p = todo.pop()
        if p in rows:
            continue
        f = dict(factor(p + 1))
        children = [z for z in f if z not in (2, 5)]
        assert all(z < p for z in children)
        rows[p] = (f.get(b, 0), f.get(gamma, 0), children)
        for z in children:
            counts[z] += f[z]
            todo.append(z)
    if any(v != 1 for v in counts.values()):
        return None
    assert set(counts) == set(rows)
    F = prod((Fraction(p + 1, p) for p in rows), start=Fraction(1))
    H = sum(h for h, _, _ in rows.values())
    W = direct + sum(w for _, w, _ in rows.values())
    assert q * F == b**H * gamma**W
    return roots, rows, direct, H, W, F


def pconst(v, d):
    return {(0,) * d: v} if v else {}


def padd(p, q, sign=1):
    out = dict(p)
    for a, c in q.items():
        out[a] = out.get(a, 0) + sign * c
        if not out[a]:
            del out[a]
    return out


def pmul(p, q):
    out = {}
    for a, c in p.items():
        for z, v in q.items():
            key = tuple(x + y for x, y in zip(a, z))
            out[key] = out.get(key, 0) + c * v
    return {a: c for a, c in out.items() if c}


def pmon(d, j, k=1):
    a = [0] * d
    a[j] = k
    return {tuple(a): 1}


def peval(p, xs):
    return sum(c * prod(x**j for x, j in zip(xs, a)) for a, c in p.items())


def norm(p):
    return sum(abs(c) for c in p.values())


def marked_polynomial(b, f, groups, dim):
    roots, rows, direct, H, W, F = f
    gamma = 7 - b
    marker = {p: j for j, group in enumerate(groups) for p in group}
    assert len(marker) == sum(map(len, groups))
    for group in groups:
        assert len({rows[p][0] for p in group}) == 1
    ps, budgets, weights = {}, {}, {}
    for p in sorted(rows):
        h, w, children = rows[p]
        z = pconst(gamma**w * (1 if p in marker else b**h), dim)
        if p in marker:
            z = pmul(z, pmon(dim, marker[p]))
        for child in children:
            z = pmul(z, ps[child])
        ps[p] = padd(z, pconst(1, dim), -1)
        budgets[p] = gamma**w * (1 if p in marker else b**h) * prod(budgets[c] for c in children)
        weight = (3 if not children and w == 0 else 2) if p in marker else 1
        weights[p] = weight * prod(weights[c] for c in children)
        assert norm(ps[p]) + 1 <= budgets[p] * weights[p]
        C['subtree_norm_checks'] += 1
    P = pconst(gamma**direct, dim)
    for p in roots:
        P = pmul(P, ps[p])
    r = len(marker)
    ell = sum(not rows[p][2] and rows[p][1] == 0 for p in marker)
    K = 2**(r - ell) * 3**ell
    H0 = sum(rows[p][0] for p in rows if p not in marker)
    T = b**H0 * gamma**W
    assert norm(P) <= K*T - (gamma**direct if roots else 0)
    C['forest_norm_checks'] += 1
    return P, H0, W, K, T


def matrix_rank(rows, d):
    a = [[Fraction(v) for v in row] for row in rows]
    rank = 0
    for j in range(d):
        pivot = next((i for i in range(rank, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        z = a[rank][j]
        a[rank] = [x/z for x in a[rank]]
        for i in range(len(a)):
            if i != rank and a[i][j]:
                z = a[i][j]
                a[i] = [x-z*y for x,y in zip(a[i], a[rank])]
        rank += 1
    return rank


def rank_check(b, q, f, terms, groups, active, common=False):
    d = len(groups) + (1 if common else len(active))
    if not d:
        return
    P, H0, W, K, T = marked_polynomial(b, f, groups, d)
    heights = [f[1][g[0]][0] for g in groups]
    exps = [terms[j][0] for j in active]
    if common:
        from math import gcd
        from functools import reduce
        scale = reduce(gcd, (e for e, _ in terms))
        powers = heights + [scale]
    else:
        powers = heights + exps
    assert peval(P, [b**u for u in powers]) == q
    left, right = P, pconst(1, d)
    frozen_cost = 0
    active_map = {j: len(groups) + k for k, j in enumerate(active)}
    for j, (e, sign) in enumerate(terms):
        if common:
            z = pmon(d, len(groups), e // scale)
        elif j in active_map:
            z = pmon(d, active_map[j])
        else:
            z = pconst(b**e, d)
            frozen_cost += abs(sign) * e
        z = padd(z, pconst(1, d))
        for _ in range(abs(sign)):
            if sign < 0:
                left = pmul(left, z)
            else:
                right = pmul(right, z)
    A = padd(left, right, -1)
    M = sum(abs(s) for _, s in terms)
    J = H0 + frozen_cost + ceil_log(b, K * 2**M * (7-b)**W) + 2
    assert norm(A) < b**J
    oldJ = H0 + frozen_cost + ceil_log(b, 2**(len(f[1])+M) * (7-b)**W) + 2
    C['new_cost_smaller' if J < oldJ else 'new_cost_equal' if J == oldJ else 'new_cost_larger'] += 1
    evaluated = sorted((sum(x*y for x,y in zip(a,powers)),a,c) for a,c in A.items())
    assert sum(c*b**v for v,_,c in evaluated) == 0
    clusters = []
    for term in evaluated:
        if not clusters or term[0] - clusters[-1][-1][0] >= J:
            clusters.append([])
        clusters[-1].append(term)
    rows = []
    for cluster in clusters:
        assert sum(c*b**v for v,_,c in cluster) == 0
        for x,y in zip(cluster,cluster[1:]):
            row = [v-u for u,v in zip(x[1],y[1])]
            assert 0 <= sum(u*v for u,v in zip(row,powers)) < J
            rows.append(row)
    assert matrix_rank(rows,d) == d
    degree_product = prod(map(len,groups))
    if common:
        assert scale**2 <= d**d * J**2 * degree_product**2
        C['common_scale_rank_checks'] += 1
    else:
        degree_product *= prod(abs(terms[j][1]) for j in active)
        for u in powers:
            assert u**2 <= d**d * J**2 * degree_product**2
            C['coordinate_bounds'] += 1
        C['independent_source_rank_checks'] += 1
    C['zero_clusters'] += len(clusters)
    C['adjacent_rows'] += len(rows)
    C['rank_systems'] += 1


def mark_choices(f):
    ps = sorted(f[1])
    choices = [[]]
    choices += [[(p,)] for p in ps]
    choices += [[(p,),(q,)] for p,q in combinations(ps,2)]
    if len(ps) >= 3:
        choices.append([(p,) for p in ps[-3:]])
    by_height = {}
    for p in ps:
        by_height.setdefault(f[1][p][0], []).append(p)
    choices += [[tuple(g)] for g in by_height.values() if len(g)>1]
    return choices


def run():
    for b, limit in ((2,32),(5,14)):
        for n in range(1,limit+1):
            host = forest(b,b**n+1)
            C['host_inputs'] += 1
            if host:
                C['ordinary_admissible_hosts'] += 1
                for marks in mark_choices(host):
                    rank_check(b,b**n+1,host,[(n,1)],marks,[0])
            terms,R,m = signed_source(n)
            q = packet_value(b,n)
            f = forest(b,q)
            C['primitive_inputs'] += 1
            if not f:
                continue
            C['locally_admissible_packets'] += 1
            assert q % b**m == 1
            if R>1:
                phiR = prod(p-1 for p,_ in factor(R))
                assert 2*q > b**(m*phiR)
                C['primitive_size_checks'] += 1
            for marks in mark_choices(f):
                rank_check(b,q,f,terms,marks,list(range(len(terms))))
                rank_check(b,q,f,terms,marks,[0])
                rank_check(b,q,f,terms,marks,list(range(len(terms))),common=True)
            for p in f[1]:
                P,H0,W,K,T = marked_polynomial(b,f,[(p,)],1)
                slope = P.get((1,),0)
                intercept = -P.get((0,),0)
                assert set(P) <= {(0,),(1,)}
                assert 1 <= slope <= T and 1 <= intercept < 2*T
                h = f[1][p][0]
                assert (intercept+1) % b**min(h,m) == 0
                assert b**min(h,m) <= 2*T
                if R>1:
                    assert b**m <= 2*T
                    C['nonbase_one_mark_scale_checks'] += 1
                else:
                    assert b**m <= 2*T*T
                    C['base_one_mark_scale_checks'] += 1
    fixtures = [(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]
    for a,e,ps in fixtures:
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in ps) == 2**(a+1)*5**e*prod(ps)
        C['known_exact_E'] += 1
        f2,f5 = forest(2,2**a+1),forest(5,5**e+1)
        assert f2 and f5
        assert set(f2[1]).isdisjoint(f5[1])
        assert set(f2[1]) | set(f5[1]) == set(ps)
        for b,n,f in ((2,a,f2),(5,e,f5)):
            for marks in mark_choices(f):
                if not marks or any(len(g)>1 for g in marks):
                    continue
                P,H0,W,K,T = marked_polynomial(b,f,marks,len(marks))
                S = sum(f[1][g[0]][0] for g in marks)
                assert T*b**S < 2*b**n
                Jfull = H0 + ceil_log(b,K*(7-b)**W) + 1
                assert norm(P)+2 < b**Jfull
                assert Jfull <= n-S+ceil_log(b,2*K)+1
                d = len(marks)+1
                assert n*n <= d**d * Jfull*Jfull
                C['uniform_full_source_checks'] += 1
    assert 2**1 == 2*1**2  # R=1 bound may attain equality.
    # Genuine E(6,1), binary source65, mark the row at prime7:
    # h=3, H0=1, W=1, T=10. The R>=3 conclusion is false here.
    f65 = forest(2,65)
    _,H0,W,_,T = marked_polynomial(2,f65,[(7,)],1)
    assert (H0,W,T) == (1,1,10)
    assert 2**6 > 2*T and 2**6 <= 2*T*T
    C['boundary_controls'] += 2
    return {'status':'PASS','counts':dict(sorted(C.items())),
            'h2_witnesses':0,'lean_run':False,
            'scope':'Exact finite regressions supplement PROOF.md. Local packets and synthetic profiles are not H2 solutions.'}


if __name__ == '__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
