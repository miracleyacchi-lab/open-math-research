"""Exact checks for weighted cancellation and arbitrary-fiber mean bounds.

The previous Boolean audit supplies only source/prime-tree fixture builders and
factorization. All inequalities, weighted code checks and fiber products below
are new. Finite limits are test choices, never hypotheses of the paper proof.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, isqrt, prod
from pathlib import Path
import importlib.util
import json
import platform
import sympy

previous = Path(__file__).resolve().parents[1] / 'boolean-cut-cancellation-20261206' / 'audit.py'
spec = importlib.util.spec_from_file_location('previous_fixture_builders', previous)
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
C, EXAMPLES = Counter(), {}


@lru_cache(None)
def subset_products(primes):
    return tuple(prod(p for i,p in enumerate(primes) if mask >> i & 1)
                 for mask in range(1 << len(primes)))


@lru_cache(None)
def subset_ratios(primes):
    return tuple(prod((Fraction(p+1,p) for i,p in enumerate(primes) if mask >> i & 1),
                      start=Fraction(1)) for mask in range(1 << len(primes)))


@lru_cache(None)
def collision_product(primes):
    ratios = subset_ratios(primes)
    value = 1
    for a,b in combinations(range(len(ratios)),2):
        z = ratios[a]/ratios[b]
        difference = abs(z.numerator-z.denominator)
        assert difference > 0
        if (a^b).bit_count() == 1:
            assert difference == 1
        value *= difference
    return value


def weighted_family(primes, members, mu, kind):
    assert mu > 1
    r, s = len(primes), len(members)
    N, R = 1 << r, prod(primes)
    products = subset_products(primes)
    members = tuple(sorted(members))
    pair_product = 1
    for a,b in combinations(members,2):
        assert products[a^b] > mu
        pair_product *= products[a^b]
    # Check every permitted projection, rather than only the smallest prefix.
    for erased, cost in enumerate(products):
        if cost <= mu:
            projections = {a & ((N-1)^erased) for a in members}
            assert len(projections) == s
            assert s <= 1 << (r-erased.bit_count())
            C['weighted_projection_checks'] += 1
    ball = tuple(mask for mask,cost in enumerate(products) if cost*cost <= mu)
    packed = [a^b for a in members for b in ball]
    assert len(packed) == len(set(packed))
    assert s*len(ball) <= N
    C['weighted_ball_packing_checks'] += 1
    if s >= 2:
        occupancy = [sum((a >> i)&1 for a in members) for i in range(r)]
        assert pair_product == prod(p**(n*(s-n)) for p,n in zip(primes,occupancy))
        assert mu**comb(s,2) < pair_product <= R**(s*s//4)
        C['exact_weighted_plotkin_checks'] += 1
    else:
        C['plotkin_zero_or_one_member_boundaries'] += 1
    C[kind+'_families'] += 1
    C[kind+'_nonempty_families'] += bool(s)
    C[kind+'_multipoint_families'] += s >= 2


def ceil_root(value, degree):
    root, exact = sympy.integer_nthroot(value,degree)
    return int(root if exact else root+1)


def check_cube(beta,d,k,alpha,primes,gs,scope,Q=None):
    gamma = 7-beta
    r, N = len(primes), 1 << len(primes)
    if not r:
        assert len(gs) == 1
        C['zero_width_boundary_cubes'] += 1
        return
    assert len(gs) == N
    t, R = gamma**k-beta**d, prod(primes)
    assert 0 < alpha < Fraction(t,beta**d) < 1
    assert all(t % g == 0 for g in gs)
    if Q is not None:
        assert R <= Q and t < Q
    products, ratios = subset_products(primes), subset_ratios(primes)
    common_moduli = {g for g in gs if g > 1}
    differences = {}
    for a,b in combinations(range(N),2):
        left,right = a & ~b,b & ~a
        raw = products[a^b]*abs(ratios[left]-ratios[right])
        assert raw.denominator == 1 and 0 < raw < products[a^b]
        ratio = ratios[a]/ratios[b]
        delta = abs(ratio.numerator-ratio.denominator)
        differences[(a,b)] = delta
        common = gcd(gs[a],gs[b])
        assert 1 <= delta <= raw <= alpha*products[a^b]
        assert delta % common == 0
        assert gs[a]*gs[b] <= t*common <= t*delta < t*products[a^b]
        assert beta**d*gs[a]*gs[b] < t*t*products[a^b]
        if (a^b).bit_count() == 1:
            assert common == delta == 1
        if common > 1:
            common_moduli.add(common)
        C['arithmetic_pair_separation_checks'] += 1
    for size in (2,3,4,5):
        if size > N:
            continue
        choices = {tuple(range(size)),tuple(range(N-size,N)),
                   tuple(sorted(sorted(range(N),key=lambda i:gs[i],reverse=True)[:size]))}
        for selected in choices:
            actual = prod(gs[i] for i in selected)
            difference_product = prod(differences[(a,b)] for a,b in combinations(selected,2))
            assert (t*difference_product) % actual == 0
            assert actual < t*R**(size*size//4)
            C['arbitrary_small_subfamily_product_checks'] += 1
    for ell,exponent in old.factor(t).items():
        common_moduli.update(ell**j for j in range(1,exponent+1))
    for m in sorted(common_moduli):
        members = [i for i,g in enumerate(gs) if g % m == 0]
        assert len(members) <= N//2
        weighted_family(primes,members,Fraction(beta**d*m,t),'shared_modulus')
    thresholds = {1,2,t,isqrt(t)+1}
    thresholds.update(gs)
    thresholds.update(g+1 for g in gs)
    for T in sorted(thresholds):
        members = [i for i,g in enumerate(gs) if g >= T]
        mu = Fraction(beta**d*T*T,t*t)
        if T*T > t:
            assert len(members) <= N//2
        if mu > 1:
            weighted_family(primes,members,mu,'whole_g_tail')
        if len(members) >= 2 and T*T > t:
            EXAMPLES.setdefault('multipoint_large_g_tail',{
                'scope':scope,'beta':beta,'d':d,'k':k,'t':t,'roots':primes,
                'T':T,'g_values':gs,'members':members,'mu_numerator':mu.numerator,
                'mu_denominator':mu.denominator,
            })
        if mu > 1 and len(members) > N//2:
            assert T*T <= t
            EXAMPLES.setdefault('source_strengthening_without_adjacency_exclusion',{
                'scope':scope,'beta':beta,'d':d,'k':k,'t':t,'roots':primes,
                'T':T,'g_values':gs,'members':members,'mu_numerator':mu.numerator,
                'mu_denominator':mu.denominator,
            })
    total_g = prod(gs)
    exponents = []
    for width in range(1,r+1):
        L = 1 << width
        Pj = prod(primes[:width])
        assert Pj**r <= R**width
        DJ = collision_product(primes[:width])
        root_bound = Pj**(L*(L-2)//4)
        assert DJ <= root_bound
        if width >= 2:
            assert DJ < root_bound
        else:
            assert DJ == root_bound == 1
        nonadjacent_pairs = L*(L-1-width)//2
        assert DJ <= alpha**nonadjacent_pairs*root_bound
        for fixed in range(1 << (r-width)):
            fiber = [gs[(fixed << width)|inside] for inside in range(L)]
            assert (t*DJ) % prod(fiber) == 0
            C['fiber_product_divisibilities'] += 1
        assert (t*DJ)**(N//L) % total_g == 0
        assert total_g <= t**(N//L)*Pj**(N*(L-2)//4)
        assert total_g <= t**(N//L)*alpha**((N//L)*nonadjacent_pairs)*Pj**(N*(L-2)//4)
        C['all_coordinate_mean_bounds'] += 1
        C['exact_source_excess_refinements'] += 1
        exponent = Fraction(1,L)+Fraction(width*(L-2),4*r)
        exponents.append(exponent)
        if Q is not None:
            # Rational exponent cleared without floating logarithms.
            assert total_g**exponent.denominator <= Q**(N*exponent.numerator)
            C['source_scale_mean_integer_checks'] += 1
    eps = min(exponents)
    if Q is not None:
        for num,den in ((1,4),(1,2),(3,5),(2,3),(3,4),(4,5),(5,6)):
            T = ceil_root(Q**num,den)
            members = [i for i,g in enumerate(gs) if g >= T]
            assert len(members)*num <= eps*den*N
            C['source_markov_tail_checks'] += 1
            C[f'source_markov_nonempty_{num}_{den}'] += bool(members)
            size = (2*den+num-1)//num
            pair_capacity = size*size//4
            fiber_width = r*(size*num-den)//(den*pair_capacity)
            assert 0 <= fiber_width < r
            assert len(members) <= min(N,(size-1)*(1 << (r-fiber_width)))
            for fixed in range(1 << (r-fiber_width)):
                selected = [i for i in members if i >> fiber_width == fixed]
                assert len(selected) <= size-1
                C['all_theta_exponential_fiber_checks'] += 1
            C['all_theta_exponential_tail_checks'] += 1
            C['all_theta_exponential_nonempty'] += bool(members)
            C['all_theta_exponential_fiber_capacity_trivial'] += (1 << fiber_width) < size
            C['all_theta_exponential_empty_tail'] += not members
            if 2*num > den:
                erased = ((2*num-den)*r)//den
                assert len(members) <= min(N//2,1 << (r-erased))
                C['source_exponential_tail_checks'] += 1
            if (num,den) == (4,5):
                assert len(members) <= 4
                C['source_four_member_threshold_checks'] += 1
                C['source_four_member_threshold_nonempty'] += bool(members)
            if (num,den) == (5,6):
                assert len(members) <= 2
                C['source_two_member_threshold_checks'] += 1
                C['source_two_member_threshold_nonempty'] += bool(members)
    C['cubes'] += 1
    C['width_'+str(r)] += 1
    C['cube_scope_'+scope] += 1


def check_profile(beta,host,d,k,scope,Q=None):
    gamma = 7-beta
    roots,parents,children = host
    vertices = frozenset(parents)
    alpha = old.abundance(vertices)-1
    t = gamma**k-beta**d
    assert old.abundance(vertices) < Fraction(gamma**k,beta**d) < 2
    assert sum(old.valuation(p+1,gamma) for p in vertices) <= k
    ideals = tuple(frozenset().union(*parts) for parts in product(*(
        tuple(old.tree_ideals(p,children)) for p in roots)))
    data = {}
    for A in ideals:
        rest = vertices-A
        frontier = tuple(sorted(p for p in rest if parents[p] not in rest))
        h = sum(old.valuation(p+1,beta) for p in rest)
        w = sum(old.valuation(p+1,gamma) for p in rest)
        V,R = beta**h*gamma**w,prod(frontier)
        Delta,u = V-R,gamma**(k-w)*R-beta**(d+h)
        assert u > 0 and Delta >= 0
        g = gcd(u,Delta)
        assert g == gcd(t,Delta) and t % g == 0
        data[A] = g,frontier
        C['cut_residual_identities'] += 1
    for A,(_,frontier) in data.items():
        selected_families = [frontier]
        if len(frontier) >= 2:
            selected_families.append(frontier[::2])
        for selected in selected_families:
            gs = [data[A | {p for i,p in enumerate(selected) if mask >> i & 1}][0]
                  for mask in range(1 << len(selected))]
            check_cube(beta,d,k,alpha,selected,gs,scope,Q)
    C['profiles_'+scope] += 1


def profile_candidates(host,beta):
    gamma = 7-beta
    W = sum(old.valuation(p+1,gamma) for p in host[1])
    count = 0
    for k in range(max(W,1),45):
        d = 0
        while beta**(d+1) < gamma**k:
            d += 1
        if d >= 1 and old.abundance(host[1]) < Fraction(gamma**k,beta**d) < 2:
            yield d,k
            count += 1
            if count == 2:
                return


def abstract_weighted_controls():
    # Every subset of cubes through dimension four; no source equation claimed.
    for r in range(1,5):
        weights = (3,7,13,31)[:r]
        products = subset_products(weights)
        N = 1 << r
        for bits in range(1 << N):
            members = [i for i in range(N) if bits >> i & 1]
            if len(members) >= 2:
                minimum = min(products[a^b] for a,b in combinations(members,2))
                mu = Fraction(2*minimum-1,2)
            else:
                mu = Fraction(prod(weights)+1)
            weighted_family(weights,members,mu,'abstract_code')
    C['abstract_families_are_not_source_witnesses'] = 1


def main():
    for beta in (2,5):
        for n in range(1,37):
            try:
                host,d,k = old.source(beta,n)
            except ValueError:
                C['rejected_small_source_inputs'] += 1
                continue
            check_profile(beta,host,d,k,'local_source',beta**n+1)
    for a,e in ((2,1),(6,1),(18,4)):
        h2,d2,k2 = old.source(2,a)
        h5,d5,k5 = old.source(5,e)
        P = set(h2[1])|set(h5[1])
        assert not set(h2[1])&set(h5[1])
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P) == 2**(a+1)*5**e*prod(P)
        check_profile(2,h2,d2,k2,'known_exact_E_outside_H2',2**a+1)
        check_profile(5,h5,d5,k5,'known_exact_E_outside_H2',5**e+1)
        C['known_exact_E_controls'] += 1
    pool = (3,7,19,31,79,127)
    for mask in range(1,1 << len(pool)):
        roots = tuple(p for i,p in enumerate(pool) if mask >> i & 1)
        host = old.forest(roots)
        for beta in (2,5):
            for d,k in profile_candidates(host,beta):
                check_profile(beta,host,d,k,'relaxed_complete_prime_forest')
    for beta,roots,d,k in (
        (2,(7,19,79),4,2),
        (2,(3,31,199),27,12),
        (2,(13,37,4999),46,20),
    ):
        check_profile(beta,old.forest(roots),d,k,'explicit_relaxed_controls')
    assert EXAMPLES['source_strengthening_without_adjacency_exclusion']['t'] == 1
    assert EXAMPLES['multipoint_large_g_tail']['T']**2 > EXAMPLES['multipoint_large_g_tail']['t']
    abstract_weighted_controls()
    epsilon_table = []
    for r in (1,2,3,4,8,16,32,64,128,256,512,1024,4096):
        candidates = [(Fraction(1,2**j)+Fraction(j*(2**j-2),4*r),j)
                      for j in range(1,min(r,(4*r).bit_length())+1)]
        epsilon,j = min(candidates)
        # Above this cutoff the second summand already exceeds 1/2.
        assert epsilon <= Fraction(1,2)
        epsilon_table.append({'r':r,'best_j':j,'numerator':epsilon.numerator,
                              'denominator':epsilon.denominator,'decimal':float(epsilon)})
    print(json.dumps({
        'status':'PASS','python':platform.python_version(),'sympy':sympy.__version__,
        'scope':'Finite exact integer/Fraction checks. Known exact E controls are outside H2. Local closures need not extend to E or H2. Relaxed prime forests and abstract weighted codes are not source witnesses. Counts overlap; no enumeration cap is a theorem premise.',
        'fixture_dependency':'../boolean-cut-cancellation-20261206/audit.py',
        'counts':dict(sorted(C.items())),'examples':EXAMPLES,'epsilon_table':epsilon_table,
    },indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
