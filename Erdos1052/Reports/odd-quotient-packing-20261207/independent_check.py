#!/usr/bin/env python3
"""Independent finite checks for prime_escape_independent.md.

Only Python's standard library is used. All factors/primality decisions in
the source and leaf fixtures use exhaustive trial division. Fractions are
exact. The optional Brun--Titchmarsh expression is only a floating-point
sanity check, not verification of the classical analytic theorem.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, log, prod, factorial, isqrt
from pathlib import Path
import hashlib
import json

C = Counter({'final_admissible_quotients_abundance_ge_2': 0,
             'final_leaf_threshold_inactive_controls': 0})


@lru_cache(None)
def factor(n):
    assert n >= 1
    original = n
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append((n, 1))
    assert prod(p ** e for p, e in out) == original
    return tuple(out)


def val(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def ordinary(p):
    return p not in (2, 5)


def prime(n):
    return n >= 2 and factor(n) == ((n, 1),)


def fset(vertices):
    return prod((F(p + 1, p) for p in vertices), start=F(1))


@lru_cache(None)
def forest(T):
    source_factors = dict(factor(T))
    roots = {p for p in source_factors if ordinary(p)}
    seen = set()
    pending = list(roots)
    children = {}
    rows = {}
    while pending:
        p = pending.pop()
        if p in seen:
            continue
        seen.add(p)
        rows[p] = dict(factor(p + 1))
        children[p] = {q for q in rows[p] if ordinary(q)}
        assert all(q < p for q in children[p])
        pending.extend(children[p] - seen)
    capacity = Counter({p: e for p, e in source_factors.items() if ordinary(p)})
    for row in rows.values():
        capacity.update({p: e for p, e in row.items() if ordinary(p)})
    legal = all(capacity[p] == 1 for p in seen)
    H = sum(row.get(2, 0) for row in rows.values())
    W = sum(row.get(5, 0) for row in rows.values())
    return dict(T=T, roots=roots, labels=seen, children=children,
                rows=rows, capacity=capacity, legal=legal, H=H, W=W,
                c=source_factors.get(5, 0), F=fset(seen))


def primes_upto(n):
    if n < 2:
        return []
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p:n+1:p] = b'\x00' * ((n-p*p)//p + 1)
    return [p for p in range(2, n + 1) if sieve[p]]


def tail_bound(m, charge):
    return F(2 * (len(primes_upto(m)) + charge + 2), 1 << m)


def leaf_palette(m, B, excluded=frozenset()):
    M = 1 << m
    leaves = set()
    mixed_pairs = 0
    exact_mixed_upper = 0
    for w in range(B + 1):
        q5 = 5 ** w
        maximum_h = max(0, ((M + 1) // q5).bit_length() - 1)
        if w:
            exact_mixed_upper += maximum_h
        for h in range(1, maximum_h + 1):
            q = (1 << h) * q5 - 1
            assert q <= M
            if w:
                mixed_pairs += 1
                assert h + 2*w <= m - 1
            if ordinary(q) and prime(q) and q not in excluded:
                leaves.add(q)
    assert mixed_pairs == exact_mixed_upper
    assert len(leaves) <= len(primes_upto(m)) + exact_mixed_upper
    assert len(leaves) <= len(primes_upto(m)) + B*m
    if m >= 2:
        assert len(leaves) <= len(primes_upto(m)) + ((m-2)**2)//4
    C['leaf_palette_enumerations'] += 1
    return leaves


def parameters(a0, B):
    Q0 = (1 << a0) + 1
    ratios = [F(5**w * Q0, 1 << ((5**w*Q0).bit_length()-1))
              for w in range(B+1)]
    R = min(ratios)
    assert R > 1
    A, den = R.numerator, R.denominator
    eta = F(A-den, 4*A)
    lower = F(2*A, A+den)
    low_mass = F(3*A+den, 2*(A+den))
    astar = 1
    while (1 << astar) * (A-den) < 2*den:
        astar += 1
    m = 1
    while tail_bound(m, B) > eta:
        m += 1
    G = a0 + 3*B + 1
    assert R-1 >= F(1, 1 << G)
    coarse_m = 2*(G+B+4)
    coarse_eta = F(1, 4*((1 << G)+1))
    assert tail_bound(coarse_m, B) <= coarse_eta
    assert coarse_m == 2*a0 + 8*B + 10
    assert coarse_m**2//4 + 1 == (a0+4*B+5)**2 + 1
    C['rational_parameter_checks'] += 1
    return dict(R=R, eta=eta, lower=lower, low_mass=low_mass,
                astar=astar, m=m, G=G, coarse_m=coarse_m)


def inspect_legal_sources():
    legal = []
    for a in range(1, 37):
        f = forest((1 << a) + 1)
        C['fully_factored_binary_sources'] += 1
        if not f['legal']:
            continue
        legal.append(a)
        roots = f['roots']
        child_labels = set().union(*(f['children'][p] for p in roots)) if roots else set()
        total_child_count = sum(len(f['children'][p]) for p in roots)
        assert total_child_count == len(child_labels)
        Hr = sum(val(p+1, 2) for p in roots)
        Wr = sum(val(p+1, 5) for p in roots)
        exact = F(((1 << a)+1), (1 << Hr) * 5**(f['c']+Wr)) * fset(roots)
        assert exact == prod(child_labels)
        if a % 2 == 0:
            assert Hr == len(roots)
        assert Hr <= 2*len(roots)
        # Integer form of J > 2^(a-Hr)/5^(c+Wr).
        assert prod(child_labels) * (1 << Hr) * 5**(f['c']+Wr) > 1 << a
        C['exact_root_layer_laws'] += 1

        labels = sorted(f['labels'])
        parents = {q:p for p in labels for q in f['children'][p]}
        for mask in range(1 << len(labels)):
            A = {p for i,p in enumerate(labels) if mask >> i & 1}
            if any(p in parents and parents[p] not in A for p in A):
                continue
            frontier = roots - A
            for p in A:
                frontier |= f['children'][p] - A
            Ha = sum(val(p+1,2) for p in A)
            Wa = sum(val(p+1,5) for p in A)
            rhs = F((1 << a)+1, (1 << Ha)*5**(f['c']+Wa))*fset(A)
            assert rhs == prod(frontier)
            C['exact_ancestor_cut_laws'] += 1
        for m in range(1, 17):
            actual_tail = sum((F(1,p) for p in labels if p > 1 << m), F(0))
            assert actual_tail <= tail_bound(m, f['W'])
            C['all_vertex_tail_controls'] += 1
    return legal


def check_prime_extensions():
    records = []
    for a0 in range(1, 7):
        base = forest((1 << a0) + 1)
        u0 = a0
        b = 1
        while u0 % 2 == 0:
            u0 //= 2
            b *= 2
        for ell in primes_upto(39):
            if ell <= 5 or u0 % ell == 0 or ell <= max(base['roots'], default=0):
                continue
            a = a0*ell
            if a > 40:
                continue
            Q = ((1 << a)+1)//((1 << a0)+1)
            roots = sorted(dict(factor(Q)))
            assert roots and 5 not in roots
            assert gcd(Q, (1 << a0)+1) == 1
            D = 2*b*ell
            r = len(roots)
            assert all((p-1) % D == 0 for p in roots)
            assert all(p >= D*(i+1)+1 for i,p in enumerate(roots))
            assert prod(D*i+1 for i in range(1,r+1)) <= Q
            assert D**r * factorial(r) < Q
            actual = sum((F(1,p) for p in roots), F(0))
            harmonic = sum((F(1,i) for i in range(1,r+1)), F(0))/D
            assert actual < harmonic
            assert Q < 1 << (a0*(ell-1))
            C['prime_extension_AP_controls'] += 1
            # BT is a numerical sanity check only.
            phi = sum(gcd(j,D)==1 for j in range(1,D+1))
            bt = 1/(D+1) + 2/phi*(1/log(D)+log(log(D)/log(2))) + log(Q)/(2*D*D*log(D))
            assert float(actual) <= bt + 1e-14
            C['BT_numeric_sanity_controls'] += 1
            full = forest((1 << a)+1)
            if full['legal']:
                assert all((p-1) % (3*D) == 0 for p in roots)
                if b >= 4:
                    assert all((p-1) % (6*D) == 0 for p in roots)
                C['admissible_mod3_refinements'] += 1
            records.append(dict(a0=a0, ell=ell, roots=roots, legal=full['legal']))
    return records


def check_exact_E():
    out = []
    for a,e in ((2,1),(6,1),(18,4)):
        bforest = forest((1 << a)+1)
        fforest = forest(5**e+1)
        assert bforest['legal'] and fforest['legal']
        assert not bforest['labels'] & fforest['labels']
        P = bforest['labels'] | fforest['labels']
        assert (((1 << a)+1)*(5**e+1)*prod(p+1 for p in P)
                == (1 << (a+1))*5**e*prod(P))
        X = bforest['c'] + bforest['W']
        Y = fforest['H']
        assert Y == (5**X).bit_length()-1
        assert bforest['H'] == a-Y
        labels = bforest['labels']
        roots = bforest['roots']
        leaves = {p for p in labels if not bforest['children'][p]}
        pure = {p for p in leaves if val(p+1,5)==0}
        assert len(pure)*(len(pure)+3)//2 <= a-Y
        assert len(leaves) <= len(pure)+X
        if labels:
            def depth(p):
                return max((1+depth(q) for q in bforest['children'][p]), default=0)
            d = max(depth(p) for p in roots)
            proper = labels-roots
            if proper:
                hmax = max(val(p+1,2) for p in proper)
                assert len(proper) <= d*len(leaves)
                assert d*hmax >= F(a-Y, len(leaves))-1  # these controls all even a
            assert sum(val(p+1,2) for p in proper) == a-Y-len(roots)
        C['known_exact_E_controls_outside_H2'] += 1
        out.append(dict(a=a,e=e,X=X,Y=Y,binary_labels=sorted(labels)))
    return out


def check_local_quotients(legal):
    out = []
    for a0 in legal:
        for a in legal:
            if a <= a0 or a % a0 or (a//a0) % 2 == 0:
                continue
            t = a//a0
            base = forest((1 << a0)+1)
            full = forest((1 << a)+1)
            Q = ((1 << a)+1)//((1 << a0)+1)
            new = forest(Q)
            assert new['legal'] and not new['labels'] & base['labels']
            assert full['labels'] == new['labels'] | base['labels']
            assert new['F'] < 2
            Bt = new['c']+new['W']
            assert Bt == full['c']+full['W']-base['c']-base['W']
            z = a-a0-new['H']
            ff = F((1 << a)+1,1 << a) / F((1 << a0)+1,1 << a0)
            assert ff*new['F'] == F(5**Bt, 1 << z)
            assert F(1,2) < ff*new['F'] < 2
            assert 0 <= z <= 3*Bt+1
            U = new['F']*F((1 << a)+1,1 << a)
            assert U == F(5**Bt*((1 << a0)+1), 1 << (z+a0))
            assert U > 1
            C['local_quotient_laws'] += 1
            for B in range(Bt, Bt+3):
                pars = parameters(a0,B)
                if a < pars['astar']:
                    C['local_threshold_inactive_controls'] += 1
                    continue
                m = pars['m']
                M = 1 << m
                low = {p for p in new['labels'] if p <= M}
                high = new['labels']-low
                assert new['F'] >= pars['lower']
                assert sum((F(1,p) for p in high), F(0)) <= tail_bound(m,B)
                assert fset(high) <= 1/(1-pars['eta'])
                assert fset(low) >= pars['low_mass'] > 1
                palette = leaf_palette(m,B,frozenset(base['labels']))
                actual_leaves = {p for p in new['labels'] if not new['children'][p]}
                assert palette & actual_leaves
                C['nonempty_local_low_leaf_hits'] += 1
            out.append(dict(a0=a0,a=a,t=t,Bt=Bt,z=z,roots=sorted(new['roots']),
                            leaves=sorted(p for p in new['labels'] if not new['children'][p]),
                            new_labels=sorted(new['labels'])))
    # Joint-source failure is certified by the quotient product, not by
    # factoring every potentially very large joint binary source.
    collisions = []
    for f1,f2 in combinations(out,2):
        if f1['a0'] != f2['a0'] or gcd(f1['t'],f2['t']) != 1:
            continue
        a0=f1['a0']
        Q0=(1 << a0)+1
        Q1=((1 << f1['a'])+1)//Q0
        Q2=((1 << f2['a'])+1)//Q0
        assert gcd((1 << f1['a'])+1,(1 << f2['a'])+1)==Q0
        assert gcd(Q1,Q2)==1
        assert ((1 << (a0*f1['t']*f2['t']))+1) % (Q1*Q2)==0
        common_leaves=set(f1['leaves']) & set(f2['leaves'])
        if common_leaves:
            merged=forest(Q1*Q2)
            assert not merged['legal']
            bad=sorted(p for p,n in merged['capacity'].items() if n>1)
            assert bad
            C['coprime_extension_leaf_collision_certificates'] += 1
            collisions.append(dict(a0=a0,t1=f1['t'],t2=f2['t'],common_leaves=sorted(common_leaves),oversupplied=bad))
    return out,collisions


def check_paths():
    for q in (3,7,19):
        for d in range(1,4):
            for Ms in product((2,4,6,10), repeat=d):
                p=q
                A=1
                correction=F(0)
                for M in Ms:
                    p=M*p-1
                    A*=M
                    correction+=F(1,A)
                assert F(p,A)==q-correction
                assert (q-1)*A < p < q*A
                C['independent_integer_path_controls'] += 1


def check_packing():
    primes=(3,7,11,13,17,19)
    FH=fset(primes)
    for S in (F(11,10),F(6,5),F(4,3),F(3,2),F(2)):
        valid=[mask for mask in range(1,1 << len(primes))
               if fset(p for i,p in enumerate(primes) if mask >> i & 1)>=S]
        N=0
        power=F(1)
        while power*S <= FH:
            power*=S
            N+=1
        N=min(N,len(primes))
        # Maximum number of disjoint qualifying low subsets by exact mask DP.
        dp={0:0}
        for mask in valid:
            for used,n in tuple(dp.items()):
                if not used & mask:
                    union=used|mask
                    dp[union]=max(dp.get(union,0),n+1)
        alpha=max(dp.values())
        assert alpha <= N
        assert S**alpha <= FH
        if valid:
            assert N>=1
            for collection in (valid,valid[::2],valid[:max(1,len(valid)//3)]):
                n=len(collection)
                E=sum(bool(x&y) for x,y in combinations(collection,2))
                assert 2*N*E >= n*(n-N)
                C['incompatibility_edge_controls'] += 1
        else:
            assert N==0
        C['exact_low_mass_packings'] += 1


def check_final_quotient_theorem():
    records = []
    for a0 in range(1,14):
        Q0=(1 << a0)+1
        for t in range(3,41//a0+1,2):
            a=a0*t
            Q=((1 << a)+1)//Q0
            f=forest(Q)
            C['final_fully_factored_quotients'] += 1
            if not f['legal']:
                continue
            Bt=f['c']+f['W']
            denominator_exp=a-f['H']
            U=f['F']*F((1 << a)+1,1 << a)
            algebraic=(F(5**Bt*Q0,1 << denominator_exp) if denominator_exp>=0
                       else F(5**Bt*Q0*(1 << -denominator_exp)))
            assert U == algebraic and U>1
            leaves={p for p in f['labels'] if not f['children'][p]}
            C['final_admissible_quotient_laws'] += 1
            if not forest((1 << a)+1)['legal']:
                C['final_quotients_in_inadmissible_full_sources'] += 1
            if f['F']>=2:
                C['final_admissible_quotients_abundance_ge_2'] += 1
            for B in range(Bt,Bt+2):
                delta=min(F(5**w*Q0,1 << ((5**w*Q0).bit_length()-1))-1
                          for w in range(B+1))
                assert 0<delta<1
                assert U>=1+delta
                G=a0+3*B+1
                assert delta>=F(1,1 << G)
                A=1
                while (1 << A)*delta<4:
                    A+=1
                m=1
                while (1 << m)*delta<8*(B+2):
                    m+=1
                coarse_A=G+2
                coarse_m=G+(B+2).bit_length()+3
                assert A<=coarse_A and m<=coarse_m
                assert (1 << coarse_A)*delta>=4
                assert (1 << coarse_m)*delta>=8*(B+2)
                assert coarse_m<=a0+4*B+6
                C['final_normalized_gap_and_threshold_checks'] += 1
                for small_m in range(1,9):
                    cutoff=1 << small_m
                    if leaves and min(leaves)>cutoff:
                        total=sum((F(1,p) for p in f['labels']),F(0))
                        assert total<=F(2*B+4,cutoff)
                        C['all_leaves_high_path_sum_controls'] += 1
                if a<A:
                    C['final_leaf_threshold_inactive_controls'] += 1
                    continue
                lower=(1+delta)/(1+delta/4)
                hypothetical_upper=1/(1-delta/4)
                assert lower>hypothetical_upper
                assert f['F']>=lower
                palette=leaf_palette(m,B)
                assert leaves & palette
                assert len(palette)<=m*m//4
                C['final_nonempty_low_leaf_hits'] += 1
            records.append(dict(a0=a0,t=t,a=a,Bt=Bt,
                                quotient=Q,leaves=sorted(leaves),
                                F=str(f['F']),full_source_legal=forest((1 << a)+1)['legal']))
    collisions=[]
    for x,y in combinations(records,2):
        if x['a0']!=y['a0'] or gcd(x['t'],y['t'])!=1:
            continue
        Q1,Q2=x['quotient'],y['quotient']
        assert gcd(Q1,Q2)==1
        a0=x['a0']
        assert ((1 << (a0*x['t']*y['t']))+1)%(Q1*Q2)==0
        common=set(x['leaves']) & set(y['leaves'])
        if common:
            merged=forest(Q1*Q2)
            assert not merged['legal']
            bad={p for p,n in merged['capacity'].items() if n>1}
            assert bad
            C['final_coprime_quotient_collision_certificates'] += 1
            if common-bad:
                C['shared_leaf_not_direct_oversupply_controls'] += 1
            collisions.append(dict(a0=a0,t1=x['t'],t2=y['t'],
                                   common_leaves=sorted(common),oversupplied=sorted(bad)))
    # Explicit boundary cases for the normalizing lemma, including
    # negative denominator exponents. These are integer controls, not sources.
    for N in range(3,500,2):
        norm=F(N,1 << (N.bit_length()-1))
        for j in range(-4,N.bit_length()+1):
            U=F(N,1 << j) if j>=0 else F(N*(1 << -j))
            if U>1:
                assert U>=norm>1
                C['signed_dyadic_normalization_controls'] += 1
    # A complete admissible forest may have abundance greater than 2.
    # This is a generic source, not asserted to be one of the binary quotients.
    synthetic=forest(13*37*109*313*499)
    assert synthetic['legal'] and synthetic['F']>2
    for m in range(1,12):
        tail=sum((F(1,p) for p in synthetic['labels'] if p>1 << m),F(0))
        assert tail<=tail_bound(m,synthetic['W'])
        C['admissible_F_gt_2_all_vertex_tail_controls'] += 1
    return records,collisions,dict(source=synthetic['T'],F=str(synthetic['F']),
                                  labels=sorted(synthetic['labels']))


def main():
    legal=inspect_legal_sources()
    ap=check_prime_extensions()
    exact=check_exact_E()
    local,collisions=check_local_quotients(legal)
    check_paths()
    check_packing()
    final_quotients,final_collisions,large_F_forest=check_final_quotient_theorem()
    for a0 in range(1,13):
        for B in range(9):
            parameters(a0,B)
    # Explicit regression for the required positive-part correction.
    assert ((1 << 20)+1)//5**9 == 0
    for m in range(1,14):
        for B in range(6):
            leaf_palette(m,B)
    output=dict(status='PASS',counts=dict(sorted(C.items())),
                legal_binary_sources_1_to_36=legal,
                known_exact_E_controls=exact,
                prime_extension_AP_fixtures=ap,
                local_quotient_fixtures=local,
                coprime_leaf_collision_fixtures=collisions,
                final_quotient_fixtures=final_quotients,
                final_collision_fixtures=final_collisions,
                admissible_F_gt_2_forest=large_F_forest,
                limitations=[
                  'All exact E controls are known examples outside H2.',
                  'Local admissible source fixtures need not extend to exact E.',
                  'No actual pair of distinct large-prime H2 extensions was constructed.',
                  'BT formula evaluations use floating-point arithmetic only as sanity checks.',
                  'Universal arithmetic and tail statements are proved in the accompanying text.',
                  'A common leaf is an intersection certificate; oversupply may occur above it.',
                  'The packing bound concerns compatible subfamilies, not all extensions.'
                ])
    output['checker_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    target=Path(__file__).with_suffix('.json')
    target.write_text(json.dumps(output,indent=2,sort_keys=True)+'\n')
    print(json.dumps(dict(status=output['status'],counts=output['counts'],
                         output=str(target)),indent=2))


if __name__=='__main__':
    main()
