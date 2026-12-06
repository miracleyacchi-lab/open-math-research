"""Exact regressions for large cancellation levels and marked forest vertices.

No input limit below is a theorem hypothesis. The previous Boolean audit is
imported only for its already-audited source/prime-tree fixture builders and
factorization helpers. All new marked, density, and product checks are here.
An independent stdlib implementation is supplied separately.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm, prod
from pathlib import Path
import importlib.util
import json
import platform
import random
import sympy

PREVIOUS = Path(__file__).resolve().parents[1] / 'boolean-cut-cancellation-20261206' / 'audit.py'
spec = importlib.util.spec_from_file_location('previous_boolean_audit', PREVIOUS)
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
COUNTS, EXAMPLES = Counter(), {}


def marked_data(labels, children, modulus, check=True):
    """Vertex IDs and integer labels are separate; repeated labels are allowed."""
    assert modulus >= 5 and modulus % 2
    parents = {v: None for v in labels}
    for v, kids in children.items():
        for q in kids:
            assert parents[q] is None
            parents[q] = v
    roots = [v for v in labels if parents[v] is None]
    root_product = prod(labels[v] for v in roots)
    marked = {v for v, p in labels.items() if (2*p+1) % modulus == 0}
    compressed_children = {v: [] for v in marked}
    compressed_roots = []
    for v in marked:
        ancestor = parents[v]
        while ancestor is not None and ancestor not in marked:
            ancestor = parents[ancestor]
        if ancestor is None:
            compressed_roots.append(v)
        else:
            compressed_children[ancestor].append(v)
    K, c = len(marked), len(compressed_roots)
    if not check:
        return K, c, marked
    F = (modulus-1)//2
    assert (modulus-1)**(K+c) <= 2**(K+c)*root_product**2
    if K:
        assert (modulus-1)**K < 2**K*root_product**2
    leaves = unary = branches = 0
    charge = Fraction(1)
    for v in marked:
        p = labels[v]
        kids = compressed_children[v]
        descendant_product = prod(labels[q] for q in kids)
        assert descendant_product <= p
        charge *= Fraction(p, descendant_product)
        if not kids:
            leaves += 1
            assert p >= F
        elif len(kids) == 1:
            unary += 1
            qid = kids[0]
            q = labels[qid]
            A, B, cur = 1, 0, qid
            while cur != v:
                parent = parents[cur]
                coefficient = (labels[parent]+1)//labels[cur]
                assert coefficient >= 2 and (labels[parent]+1) % labels[cur] == 0
                A, B = coefficient*A, coefficient*B+1
                cur = parent
            assert p == A*q-B and 1 <= B <= A-1
            assert (A+2*B-1) % modulus == 0
            assert modulus <= 3*A-3
            assert 2*p*p > (modulus-1)*q*q
            COUNTS['compressed_unary_affine_checks'] += 1
        else:
            branches += 1
            COUNTS['compressed_branch_antichain_checks'] += 1
    assert K+c <= unary+2*leaves
    assert branches <= leaves-c
    assert charge == prod(labels[v] for v in compressed_roots)
    assert charge <= root_product
    assert charge**2 >= F**(K+c)
    assert F**3 >= modulus
    if gcd(modulus, 10) == 1:
        assert F**2 >= modulus
    COUNTS['marked_root_product_integer_checks'] += 1
    COUNTS['marked_nonempty_cases'] += bool(K)
    if K and F**(K+c) == root_product**2:
        COUNTS['nonempty_equality_cases'] += 1
    return K, c, marked


def check_labelled_forest(labels, children, scope):
    for v, p in labels.items():
        assert p >= 3 and p % 2 == 1
        child_product = prod(labels[q] for q in children[v])
        assert (p+1) % child_product == 0
        assert (p+1)//child_product >= 2
    moduli = set(range(5, 102, 2))
    moduli.update(2*p+1 for p in labels.values())
    for m in sorted(moduli):
        marked_data(labels, children, m)
    COUNTS['labelled_forests_' + scope] += 1


def full_ideals(roots, children):
    return tuple(frozenset().union(*parts) for parts in product(*(
        tuple(old.tree_ideals(p, children)) for p in roots)))


def prime_power_levels(t):
    return tuple(ell**j for ell, exponent in old.factor(t).items()
                 for j in range(1, exponent+1))


def check_profile(beta, host, d, k, scope, source_Q=None):
    gamma = 7-beta
    roots, parents, children = host
    vertices = frozenset(parents)
    R0 = prod(roots)
    t = gamma**k-beta**d
    assert t > 0 and gcd(t, 10) == 1
    assert old.abundance(vertices) < Fraction(gamma**k, beta**d) < 2
    if source_Q is not None:
        assert R0 <= source_Q and t < source_Q
    b = {p: old.valuation(p+1, beta) for p in vertices}
    c = {p: old.valuation(p+1, gamma) for p in vertices}
    assert sum(c.values()) <= k
    ideals = full_ideals(roots, children)
    rows, frontiers = {}, {}
    for A in ideals:
        rest = vertices-A
        frontier = tuple(sorted(p for p in rest if parents[p] not in rest))
        h, w = sum(b[p] for p in rest), sum(c[p] for p in rest)
        V, R = beta**h*gamma**w, prod(frontier)
        Delta, u = V-R, gamma**(k-w)*R-beta**(d+h)
        assert Delta >= 0 and u > 0
        assert u+gamma**(k-w)*Delta == beta**h*t
        g = gcd(u, Delta)
        assert g == gcd(t, Delta)
        rows[A] = g
        frontiers[A] = frontier
        assert R <= R0
        COUNTS['profile_cut_gcd_identities'] += 1
    assert len(set(frontiers.values())) == len(ideals)
    levels = prime_power_levels(t)
    high = defaultdict(set)
    for A in ideals:
        frontier = frontiers[A]
        r = len(frontier)
        if r < 3:
            COUNTS['excluded_frontiers_width_below_three'] += 1
            continue
        N = 1 << r
        gs = [rows[A | {p for i, p in enumerate(frontier) if mask >> i & 1}]
              for mask in range(N)]
        E0 = gcd(*(lcm(abs(p-q), p+q+1) for p, q in combinations(frontier, 2)))
        cQ = gcd(t, E0)
        cL = gcd(t, gcd(*(2*p+1 for p in frontier)))
        assert cQ % cL == 0
        bound = t**(N//4)*cQ**(N//8)*cL**(N//8)
        assert bound % prod(gs) == 0
        if cL >= 5:
            assert cL**r < prod(frontier) <= R0
            COUNTS['linear_gcd_root_product_bounds'] += 1
        COUNTS['three_factor_product_divisibilities'] += 1
        if bound < (t*cQ)**(N//4):
            COUNTS['strict_product_bound_improvements'] += 1
            EXAMPLES.setdefault('strict_three_factor_improvement', {
                'scope': scope, 'beta': beta, 'd': d, 'k': k, 't': t,
                'frontier': frontier, 'c_Q': cQ, 'c_L': cL,
                'old_bound': (t*cQ)**(N//4), 'new_bound': bound,
                'actual_product': prod(gs),
            })
        for m in levels:
            support = [mask for mask, g in enumerate(gs) if g % m == 0]
            linear = all((2*p+1) % m == 0 for p in frontier)
            assert len(support) <= N//2
            if m >= 5 and cQ % m == 0:
                assert m**(r-1) < prod(frontier) <= R0
                COUNTS['quadratic_prime_power_root_product_checks'] += 1
            if m >= 5 and m**(r-1) >= R0:
                assert cQ % m != 0
                assert 4*len(support) <= N
                COUNTS['large_level_quarter_density_checks'] += 1
            if not linear:
                assert 8*len(support) <= 3*N
            else:
                assert len(support) in (0, N//2)
                if support:
                    parity = support[0].bit_count() % 2
                    assert support == [i for i in range(N) if i.bit_count() % 2 == parity]
            if 8*len(support) > 3*N:
                assert linear and len(support) == N//2
                COUNTS['positive_half_density_states'] += 1
                if m >= 5:
                    high[m].add(A)
                    assert prod(frontier) > m**r
                    assert m**3 < R0
                    COUNTS['positive_large_half_density_states'] += 1
                    EXAMPLES.setdefault('positive_large_half_density', {
                        'scope': scope, 'beta': beta, 'd': d, 'k': k,
                        't': t, 'm': m, 'frontier': frontier,
                        'support': support, 'cube_size': N,
                        'root_product': R0,
                    })
            COUNTS['prime_power_density_classifications'] += 1
    labels = {p: p for p in vertices}
    marks = {}
    for m in levels:
        if m < 5:
            continue
        K, root_count, marked = marked_data(labels, children, m)
        marks[m] = (K, root_count)
        assert all(set(frontiers[A]) <= marked for A in high[m])
        assert len(high[m]) <= 2**K
        # Count marked antichains directly through their unique cut frontiers.
        all_marked_frontiers = sum(set(frontiers[A]) <= marked for A in ideals)
        assert len(high[m]) <= all_marked_frontiers <= 2**K
        COUNTS['all_ideal_exception_counts'] += 1
    for threshold in (5, 7, 9, 16, 32, 64, 128, 256):
        representatives = []
        for ell, exponent in old.factor(t).items():
            valid = [ell**j for j in range(1, exponent+1) if ell**j >= threshold]
            if valid:
                representatives.append(min(valid))
        assert t % prod(representatives) == 0
        assert threshold**len(representatives) <= t
        union_all = set().union(*(high[m] for m in levels if m >= threshold))
        union_reps = set().union(*(high[m] for m in representatives))
        assert union_all <= union_reps
        assert len(union_all) <= sum(2**marks[m][0] for m in representatives)
        COUNTS['simultaneous_level_union_checks'] += 1
    if source_Q is not None:
        for numerator, denominator in ((1,8), (1,6), (1,4), (1,3), (1,2), (1,1), (2,1)):
            valid = [m for m in levels if m >= 5 and m**denominator >= source_Q**numerator]
            union = set().union(*(high[m] for m in valid))
            for m in valid:
                K, root_count = marks[m]
                assert (K+root_count)*numerator <= 4*denominator
            ceiling = (4*denominator+numerator-1)//numerator
            assert len(union)*numerator < denominator*2**ceiling
            if 3*numerator >= denominator:
                assert not union
            COUNTS['source_scale_uniform_bounds'] += 1
    COUNTS['profiles_' + scope] += 1


def profile_candidates(host, beta, limit=2):
    gamma = 7-beta
    W = sum(old.valuation(p+1, gamma) for p in host[1])
    used = 0
    for k in range(max(W, 1), 45):
        d = 0
        while beta**(d+1) < gamma**k:
            d += 1
        if d >= 1 and old.abundance(host[1]) < Fraction(gamma**k, beta**d) < 2:
            yield d, k
            used += 1
            if used == limit:
                return


def main():
    check_labelled_forest({}, {}, 'empty')
    prime_hosts = []
    for p in sympy.primerange(3, 10001):
        p = int(p)
        if p == 5:
            continue
        try:
            parents, children = old.prime_tree(p)
        except ValueError:
            COUNTS['rejected_prime_tree_candidates'] += 1
            continue
        check_labelled_forest({v: v for v in parents}, children, 'actual_prime_rows')
        prime_hosts.append((p, parents, children))
    # A genuine binary branch with all three labels marked modulo 7.
    parents, children = old.prime_tree(1193)
    assert set(parents) == {1193, 3, 199} and sympy.isprime(1193)
    K, c, _ = marked_data({v:v for v in parents}, children, 7)
    assert K == 3 and c == 1
    EXAMPLES['all_marked_binary_prime_tree'] = {'roots':[1193], 'rows':{'1193':[3,199]}, 'm':7, 'K':K, 'compressed_roots':c}
    rng = random.Random(105220261206)
    for _ in range(240):
        labels, children, available = {}, {}, []
        for i in range(rng.randrange(1, 37)):
            width = rng.randrange(min(len(available), 3)+1)
            kids = tuple(rng.sample(available, width))
            available = [v for v in available if v not in kids]
            multiplier = rng.choice((2,4,8,10,16,20,32,50)) if kids else rng.choice((4,8,10,16,20,32,50))
            children[i] = kids
            labels[i] = multiplier*prod(labels[q] for q in kids)-1
            available.append(i)
        check_labelled_forest(labels, children, 'relaxed_integer_rows')
    for m in (5,7,9,11,25,27,49,81):
        F = (m-1)//2
        first = F if F >= 3 and F % 2 else F+m
        labels, children = {0:first}, {0:()}
        for i in range(1, 24):
            labels[i] = (m-1)*labels[i-1]-1
            children[i] = (i-1,)
        assert all((2*p+1) % m == 0 for p in labels.values())
        check_labelled_forest(labels, children, 'long_all_marked_integer_chains')
    for beta in (2,5):
        for n in range(1,37):
            try:
                host, d, k = old.source(beta,n)
            except ValueError:
                COUNTS['rejected_small_source_inputs'] += 1
                continue
            check_profile(beta, host, d, k, 'local_source', beta**n+1)
    for a,e in ((2,1),(6,1),(18,4)):
        h2,d2,k2 = old.source(2,a)
        h5,d5,k5 = old.source(5,e)
        P = set(h2[1]) | set(h5[1])
        assert not set(h2[1]) & set(h5[1])
        unitary_n = 2**a*5**e*prod(P)
        supplies = [2**a+1,5**e+1]+[p+1 for p in P]
        assert prod(supplies) == 2*unitary_n
        check_profile(2,h2,d2,k2,'known_exact_E_outside_H2',2**a+1)
        check_profile(5,h5,d5,k5,'known_exact_E_outside_H2',5**e+1)
        COUNTS['known_exact_E_controls'] += 1
        if (a,e) == (18,4):
            rest = {7,19,37}
            assert all(q in rest for p in rest for q in h2[2][p])
            R = prod(p for p in rest if h2[1][p] not in rest)
            h = sum(old.valuation(p+1,2) for p in rest)
            w = sum(old.valuation(p+1,5) for p in rest)
            V, j = 2**h*5**w, k2-w
            Delta,u = V-R,5**j*R-2**(d2+h)
            assert (R,V,Delta,u,gcd(u,Delta)) == (259,320,61,2379,61)
            assert gcd(61,unitary_n) == 1 and all(s % 61 for s in supplies)
            EXAMPLES['cancellation_without_supply_capacity'] = {
                'a':a,'e':e,'P':sorted(P),'n':unitary_n,'rest':sorted(rest),
                'd':d2,'k':k2,'h':h,'w':w,'j':j,'R':R,'V':V,
                'Delta':Delta,'u':u,'g':gcd(u,Delta),'L':39,
                'all_actual_supply_rows_coprime_to_61':True,'inside_H2':False,
            }
    leaf_pool = (3,7,19,31,79,127)
    for mask in range(1,1 << len(leaf_pool)):
        roots = tuple(p for i,p in enumerate(leaf_pool) if mask >> i & 1)
        host = old.forest(roots)
        for beta in (2,5):
            for d,k in profile_candidates(host,beta):
                check_profile(beta,host,d,k,'relaxed_complete_prime_forest')
    for roots in ((3,31,199),(1193,31),(59,31),(59,7,199,31),(131,19,31)):
        try:
            host = old.forest(roots)
        except ValueError:
            COUNTS['rejected_extra_relaxed_forests'] += 1
            continue
        for beta in (2,5):
            for d,k in profile_candidates(host,beta):
                check_profile(beta,host,d,k,'relaxed_complete_prime_forest')
    check_profile(2,old.forest((3,31,199)),27,12,'relaxed_positive_saturation_fixture')
    assert EXAMPLES['positive_large_half_density']['m'] >= 5
    assert COUNTS['strict_product_bound_improvements'] > 0
    assert COUNTS['positive_large_half_density_states'] > 0
    assert COUNTS['compressed_unary_affine_checks'] > 0
    assert COUNTS['compressed_branch_antichain_checks'] > 0
    assert COUNTS['nonempty_equality_cases'] > 0
    print(json.dumps({
        'status':'PASS','python':platform.python_version(),'sympy':sympy.__version__,
        'scope':'Finite exact checks; local sources need not complete to E or H2. Known exact E controls lie outside H2. Relaxed prime and integer forests are not source-equation witnesses. Counts overlap. No test cap is a theorem premise.',
        'fixture_dependency':'../boolean-cut-cancellation-20261206/audit.py',
        'counts':dict(sorted(COUNTS.items())),'examples':EXAMPLES,
    },indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
