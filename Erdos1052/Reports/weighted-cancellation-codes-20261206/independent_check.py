"""Independent regressions for weighted Boolean cancellation codes.

The standard-library forest builders, ideal enumerator, and relaxed-target
selection are copied/adapted from this agent's earlier linear_independent_check.py.
That reuse is fixture infrastructure, not a second independent forest design.
The weighted-code checks below are newly implemented. No primary audit is imported.
All size/depth/exponent caps below are finite testing choices, not theorem premises.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, islice
from math import gcd, isqrt, prod
from pathlib import Path
import hashlib
import json
import platform


COUNTS = Counter()
EXAMPLES = {}


def trial_factor(value):
    assert value >= 1
    result = {}
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            result[divisor] = result.get(divisor, 0) + 1
            value //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if value > 1:
        result[value] = result.get(value, 0) + 1
    return result


def valuation(value, prime):
    answer = 0
    while value % prime == 0:
        value //= prime
        answer += 1
    return answer


def is_prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


def build_prime_forest(root_labels):
    labels, parent, children, smooth = [], [], [], []
    seen = set()

    def visit(label, parent_index):
        if label in seen or label in (2, 5) or not is_prime(label):
            raise ValueError('not a distinct ordinary prime forest')
        seen.add(label)
        row = trial_factor(label + 1)
        ordinary = [q for q in sorted(row) if q not in (2, 5)]
        if any(row[q] != 1 for q in ordinary):
            raise ValueError('repeated ordinary child')
        index = len(labels)
        labels.append(label)
        parent.append(parent_index)
        children.append([])
        smooth.append(2 ** row.get(2, 0) * 5 ** row.get(5, 0))
        for child_label in ordinary:
            children[index].append(visit(child_label, index))
        return index

    roots = [visit(label, None) for label in root_labels]
    return labels, parent, children, smooth, roots


def ideal_masks(host):
    parent = host[1]
    for mask in range(1 << len(parent)):
        if all(not (mask >> i & 1) or ancestor is None or (mask >> ancestor & 1)
               for i, ancestor in enumerate(parent)):
            yield mask


def abundance(host):
    return prod((Fraction(p + 1, p) for p in host[0]), start=Fraction(1))


def relaxed_targets(host):
    if abundance(host) >= 2:
        return
    for beta in (2, 5):
        gamma = 7 - beta
        start = max(1, sum(valuation(value, gamma) for value in host[3]))
        found = 0
        for transfer in range(start, start + 18):
            degree = 0
            while beta ** (degree + 1) < gamma ** transfer:
                degree += 1
            if degree and abundance(host) < Fraction(gamma ** transfer, beta ** degree) < 2:
                yield beta, degree, transfer
                found += 1
                if found == 2:
                    break


def common_moduli(cancellation):
    """Finite candidates, not a claim to enumerate every divisor of large t."""
    values = set(cancellation)
    values.update(gcd(a, b) for a, b in combinations(cancellation, 2))
    candidates = set(values)
    for value in values:
        if value <= 2000000:
            divisors = [1]
            for prime, exponent in trial_factor(value).items():
                old = tuple(divisors)
                divisors += [d * prime ** k for k in range(1, exponent + 1) for d in old]
            candidates.update(divisors)
    return sorted(value for value in candidates if value > 1)


def weighted_code_check(primes, family, mu, label):
    """Check actual projections and translated balls, not only their formulas."""
    assert mu > 1
    size, dimension = len(family), len(primes)
    number = 1 << dimension
    product_by_mask = [prod(p for i, p in enumerate(primes) if mask >> i & 1)
                       for mask in range(number)]
    root_product = prod(primes)
    for left, right in combinations(family, 2):
        assert product_by_mask[left ^ right] > mu
        COUNTS[label + '_pair_distances'] += 1
    # Every coordinate set whose product is <= mu may be forgotten injectively.
    for erased in range(number):
        if product_by_mask[erased] <= mu:
            retained = (number - 1) ^ erased
            projected = {word & retained for word in family}
            assert len(projected) == size
            assert size * (1 << erased.bit_count()) <= number
            COUNTS[label + '_coordinate_projections'] += 1
    # Verify the advertised smallest-coordinate prefix as well.
    prefix, prefix_product = 0, 1
    for prime in sorted(primes):
        if prefix_product * prime > mu:
            break
        prefix_product *= prime
        prefix += 1
    assert size * 2 ** prefix <= number
    COUNTS[label + '_prefix_bounds'] += 1
    # Multiplicative radius condition P_J^2 <= mu, using Fraction comparisons.
    ball = [word for word in range(number) if product_by_mask[word] ** 2 <= mu]
    translated = [{center ^ word for word in ball} for center in family]
    union = set().union(*translated) if translated else set()
    assert len(union) == size * len(ball)
    assert size * len(ball) <= number
    COUNTS[label + '_ball_packings'] += 1
    if size >= 2:
        pair_product = prod(product_by_mask[a ^ b] for a, b in combinations(family, 2))
        exponent = size * (size - 1) // 2
        assert mu ** exponent < pair_product
        assert pair_product <= root_product ** (size * size // 4)
        assert mu ** exponent < root_product ** (size * size // 4)
        # Direct column counting checks the exponent identity independently.
        columns = [sum(word >> i & 1 for word in family) for i in range(dimension)]
        assert pair_product == prod(p ** (count * (size - count))
                                    for p, count in zip(primes, columns))
        COUNTS[label + '_nontrivial_pair_product_bounds'] += 1
    COUNTS[label + '_families'] += 1
    COUNTS[label + '_empty_families'] += size == 0
    COUNTS[label + '_singleton_families'] += size == 1
    if size >= 3 and label + '_size_at_least_three' not in EXAMPLES:
        EXAMPLES[label + '_size_at_least_three'] = {
            'primes': primes, 'family': family,
            'mu_numerator': str(mu.numerator), 'mu_denominator': str(mu.denominator),
            'ball_size': len(ball), 'prefix_size': prefix,
        }


def global_product_check(primes, cancellation, t, source_q):
    """Use exact reduced pair differences on small fibers; all-k coarse bounds."""
    dimension = len(primes)
    number = 1 << dimension
    root_product = prod(primes)
    total_cancellation = prod(cancellation)
    ordered_positions = sorted(range(dimension), key=lambda i: primes[i])
    for k in range(1, dimension + 1):
        positions = ordered_positions[:k]
        selected = [primes[i] for i in positions]
        selected_product = prod(selected)
        length = 1 << k
        assert selected_product ** dimension <= root_product ** k
        coarse_bound = t ** (number // length) * selected_product ** (number * (length - 2) // 4)
        assert total_cancellation <= coarse_bound
        COUNTS['all_k_global_product_bounds'] += 1
        if k <= 4:
            values = [prod((Fraction(p + 1, p) for j, p in enumerate(selected) if word >> j & 1),
                           start=Fraction(1)) for word in range(length)]
            collision_product = 1
            for left, right in combinations(range(length), 2):
                ratio = values[left] / values[right]
                difference = abs(ratio.numerator - ratio.denominator)
                assert difference >= 1
                if (left ^ right).bit_count() == 1:
                    assert difference == 1
                collision_product *= difference
            assert collision_product <= selected_product ** (length * (length - 2) // 4)
            coordinate_mask = sum(1 << i for i in positions)
            for base in range(number):
                if base & coordinate_mask:
                    continue
                factors = []
                for word in range(length):
                    index = base
                    for j, position in enumerate(positions):
                        if word >> j & 1:
                            index |= 1 << position
                    factors.append(cancellation[index])
                assert (t * collision_product) % prod(factors) == 0
                COUNTS['small_k_fiber_integer_divisibilities'] += 1
            assert (t * collision_product) ** (number // length) % total_cancellation == 0
            COUNTS['small_k_collision_product_bounds'] += 1
        if source_q is not None:
            alpha = Fraction(1, length) + Fraction(k * (length - 2), 4 * dimension)
            for numerator, denominator, name in ((1, 4, 'one_fourth'), (1, 2, 'one_half'),
                                                 (4, 5, 'four_fifths'), (5, 6, 'five_sixths')):
                size = sum(g ** denominator >= source_q ** numerator for g in cancellation)
                assert Fraction(size * numerator, number * denominator) <= alpha
                COUNTS['actual_source_global_product_tail_' + name] += 1
                COUNTS['actual_source_global_product_tail_nonempty_' + name] += size > 0


def small_subset_product_check(primes, cancellation, t, pair_differences):
    """Exact subset gcd-product budgets; bounded samples for large cubes."""
    number = len(cancellation)
    root_product = prod(primes)
    ordered_by_g = sorted(range(number), key=lambda i: (-cancellation[i], i))
    for size in range(2, min(4, number) + 1):
        iterator = combinations(range(number), size)
        subsets = set(iterator if number <= 8 else islice(iterator, 64))
        subsets.add(tuple(sorted(ordered_by_g[:size])))
        for subset in sorted(subsets):
            differences = prod(pair_differences[a, b] for a, b in combinations(subset, 2))
            gcds = prod(gcd(cancellation[a], cancellation[b]) for a, b in combinations(subset, 2))
            actual = prod(cancellation[i] for i in subset)
            assert (t * gcds) % actual == 0
            assert differences % gcds == 0
            assert (t * differences) % actual == 0
            assert differences < root_product ** (size * size // 4)
            COUNTS['small_subset_gcd_product_divisibilities'] += 1
            COUNTS['small_subset_with_multiple_nonunit_g'] += sum(cancellation[i] > 1 for i in subset) >= 2


def exponential_fiber_tail_check(primes, cancellation, source_q):
    """The new all-theta fiber bound, using exact rational floor calculations."""
    dimension = len(primes)
    number = 1 << dimension
    positions_by_size = sorted(range(dimension), key=lambda i: primes[i])
    for numerator, denominator, name in ((1, 4, 'one_fourth'), (1, 2, 'one_half'),
                                         (4, 5, 'four_fifths'), (5, 6, 'five_sixths')):
        size = (2 * denominator + numerator - 1) // numerator
        pair_exponent = size * size // 4
        k = dimension * (size * numerator - denominator) // (denominator * pair_exponent)
        assert 0 <= k < dimension
        assert Fraction(1) + Fraction(k * pair_exponent, dimension) <= Fraction(size * numerator, denominator)
        positions = positions_by_size[:k]
        coordinate_mask = sum(1 << i for i in positions)
        length = 1 << k
        selected_product = prod(primes[i] for i in positions)
        assert selected_product ** dimension <= source_q ** k
        tail = {i for i, g in enumerate(cancellation) if g ** denominator >= source_q ** numerator}
        assert len(tail) * length <= number * (size - 1)
        for base in range(number):
            if base & coordinate_mask:
                continue
            members = []
            for word in range(length):
                index = base
                for j, position in enumerate(positions):
                    if word >> j & 1:
                        index |= 1 << position
                if index in tail:
                    members.append(index)
            assert len(members) <= size - 1
            COUNTS['actual_source_exponential_fibers_' + name] += 1
            COUNTS['actual_source_exponential_nonempty_fibers_' + name] += bool(members)
            COUNTS['actual_source_exponential_empty_fibers_' + name] += not members
            COUNTS['actual_source_exponential_capacity_vacuous_' + name] += length < size
            COUNTS['actual_source_exponential_nonempty_nontrivial_capacity_' + name] += bool(members) and length >= size
        COUNTS['actual_source_exponential_cube_bounds_' + name] += 1


def check_profile(host, beta, degree, transfer, scope, source_q=None):
    labels, parent, children, smooth, roots = host
    gamma = 7 - beta
    beta_power = beta ** degree
    t = gamma ** transfer - beta_power
    assert 0 < t < beta_power
    assert abundance(host) < Fraction(gamma ** transfer, beta_power) < 2
    assert transfer >= sum(valuation(value, gamma) for value in smooth)
    if source_q is not None:
        assert t < source_q
        assert source_q % prod(labels[i] for i in roots) == 0
    data = {}
    for mask in ideal_masks(host):
        remaining = [i for i in range(len(labels)) if not (mask >> i & 1)]
        frontier = [i for i in remaining if parent[i] is None or (mask >> parent[i] & 1)]
        h = sum(valuation(smooth[i], beta) for i in remaining)
        w = sum(valuation(smooth[i], gamma) for i in remaining)
        v = prod(smooth[i] for i in remaining)
        r = prod(labels[i] for i in frontier)
        reverse = v - r
        forward = gamma ** (transfer - w) * r - beta ** (degree + h)
        assert reverse >= 0 and forward > 0
        cancellation = gcd(reverse, forward)
        assert t % cancellation == 0
        data[mask] = (frontier, cancellation)
    for base, (frontier, _) in data.items():
        dimension = len(frontier)
        if dimension == 0:
            continue
        number = 1 << dimension
        primes = [labels[i] for i in frontier]
        cancellation = []
        for word in range(number):
            mask = base
            for position, vertex in enumerate(frontier):
                if word >> position & 1:
                    mask |= 1 << vertex
            cancellation.append(data[mask][1])
        global_product_check(primes, cancellation, t, source_q)
        pair_differences = {}
        for left, right in combinations(range(number), 2):
            differing = [p for i, p in enumerate(primes) if (left ^ right) >> i & 1]
            sym_product = prod(differing)
            left_only = [p for i, p in enumerate(primes) if left >> i & 1 and not (right >> i & 1)]
            right_only = [p for i, p in enumerate(primes) if right >> i & 1 and not (left >> i & 1)]
            f_left = prod((Fraction(p + 1, p) for p in left_only), start=Fraction(1))
            f_right = prod((Fraction(p + 1, p) for p in right_only), start=Fraction(1))
            raw_difference = sym_product * abs(f_left - f_right)
            reduced_ratio = f_left / f_right
            pair_differences[left, right] = abs(reduced_ratio.numerator - reduced_ratio.denominator)
            assert raw_difference.denominator == 1 and raw_difference > 0
            assert raw_difference < sym_product
            assert beta_power * raw_difference < t * sym_product
            common = gcd(cancellation[left], cancellation[right])
            assert raw_difference.numerator % common == 0
            g_product = cancellation[left] * cancellation[right]
            assert g_product < t * sym_product
            assert beta_power * g_product < t * t * sym_product
            COUNTS['cube_pair_integer_inequalities'] += 1
            if beta_power > t:
                COUNTS['strict_strengthening_pair_instances'] += 1
        small_subset_product_check(primes, cancellation, t, pair_differences)
        if source_q is not None:
            exponential_fiber_tail_check(primes, cancellation, source_q)
        for modulus in common_moduli(cancellation):
            family = [word for word, g in enumerate(cancellation) if g % modulus == 0]
            mu = Fraction(beta_power * modulus, t)
            weighted_code_check(primes, family, mu, 'common_modulus')
        # Every distinct observed cancellation value is used as a tail threshold.
        for threshold in sorted(set(cancellation)):
            family = [word for word, g in enumerate(cancellation) if g >= threshold]
            mu = Fraction(beta_power * threshold * threshold, t * t)
            COUNTS['observed_tail_thresholds'] += 1
            if mu <= 1:
                COUNTS['tail_thresholds_with_mu_at_most_one'] += 1
                continue
            weighted_code_check(primes, family, mu, 'large_g_tail')
            if source_q is not None:
                for numerator, denominator, cap, name in ((5, 6, 2, 'five_sixths'),
                                                         (4, 5, 4, 'four_fifths')):
                    if threshold ** denominator >= source_q ** numerator:
                        assert len(family) <= cap
                        COUNTS['actual_source_observed_threshold_' + name] += 1
        if source_q is not None:
            for numerator, denominator, cap, name in ((5, 6, 2, 'five_sixths'),
                                                     (4, 5, 4, 'four_fifths')):
                family = [word for word, g in enumerate(cancellation)
                          if g ** denominator >= source_q ** numerator]
                assert len(family) <= cap
                COUNTS['actual_source_fixed_tail_' + name] += 1
                COUNTS['actual_source_fixed_tail_nonempty_' + name] += bool(family)
                COUNTS['actual_source_fixed_tail_at_least_two_' + name] += len(family) >= 2
        COUNTS['cubes_dimension_' + str(dimension)] += 1
    COUNTS[scope + '_profiles'] += 1
    COUNTS['profile_ideals'] += len(data)


def main():
    leaf_pool = (3, 7, 19, 31, 79, 127)
    for subset in range(1, 1 << len(leaf_pool)):
        host = build_prime_forest(tuple(p for i, p in enumerate(leaf_pool) if subset >> i & 1))
        for beta, degree, transfer in relaxed_targets(host):
            check_profile(host, beta, degree, transfer, 'relaxed_prime')
    check_profile(build_prime_forest((3, 31, 199)), 2, 27, 12, 'positive_relaxed_saturation')
    # Cheap two-branch support return: this is a relaxed profile, not a source.
    check_profile(build_prime_forest((13, 37, 4999)), 2, 46, 20, 'cheap_return_relaxed')
    source_cache = {}
    for beta, last in ((2, 20), (5, 14)):
        gamma = 7 - beta
        for exponent in range(1, last + 1):
            fs = trial_factor(beta ** exponent + 1)
            ordinary = [p for p in fs if p not in (2, 5)]
            try:
                if any(fs[p] != 1 for p in ordinary):
                    raise ValueError('source ordinary multiplicity')
                host = build_prime_forest(tuple(sorted(ordinary)))
                degree = exponent - sum(valuation(value, beta) for value in host[3])
                transfer = fs.get(gamma, 0) + sum(valuation(value, gamma) for value in host[3])
                if len(host[0]) > 12 or degree < 1 or not abundance(host) < Fraction(gamma ** transfer, beta ** degree) < 2:
                    raise ValueError('source or enumeration restriction')
            except ValueError:
                COUNTS['rejected_local_source_inputs'] += 1
                continue
            source_cache[beta, exponent] = host
            check_profile(host, beta, degree, transfer, 'local_source', source_q=beta ** exponent + 1)
    for a, e in ((2, 1), (6, 1), (18, 4)):
        labels = source_cache[2, a][0] + source_cache[5, e][0]
        assert len(set(labels)) == len(labels)
        assert ((2 ** a + 1) * (5 ** e + 1) * prod(p + 1 for p in labels)
                == 2 ** (a + 1) * 5 ** e * prod(labels))
        COUNTS['known_exact_E_controls_outside_H2'] += 1
    # Keep genuine zero coverage visible instead of omitting its keys.
    for name in ('five_sixths', 'four_fifths'):
        for prefix in ('actual_source_observed_threshold_', 'actual_source_fixed_tail_',
                       'actual_source_fixed_tail_nonempty_', 'actual_source_fixed_tail_at_least_two_'):
            COUNTS[prefix + name] += 0
    for name in ('one_fourth', 'one_half', 'four_fifths', 'five_sixths'):
        COUNTS['actual_source_global_product_tail_' + name] += 0
        COUNTS['actual_source_global_product_tail_nonempty_' + name] += 0
        for prefix in ('actual_source_exponential_fibers_', 'actual_source_exponential_nonempty_fibers_',
                       'actual_source_exponential_empty_fibers_', 'actual_source_exponential_capacity_vacuous_',
                       'actual_source_exponential_nonempty_nontrivial_capacity_',
                       'actual_source_exponential_cube_bounds_'):
            COUNTS[prefix + name] += 0
    result = {
        'status': 'PASS', 'python': platform.python_version(),
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'fixture_reuse': 'Standard-library trial division, complete-forest builder, ideal enumeration, abundance, and relaxed-target selection are copied/adapted from this agent\'s linear_independent_check.py. This is an independent weighted-check implementation, not a newly independent forest-builder implementation. No primary audit is imported.',
        'scope': 'Exact integers and Fractions. All observed g values are tail thresholds. Common moduli are observed factors and pairwise gcds, expanded to all divisors for values at most 2000000. Widths 1 and 2 are included. Global product bounds use every k=1,...,r; reduced collision products are computed for k<=4. Subset gcd-product checks use sizes 2..4, all subsets for cube size<=8, otherwise the first 64 combinations plus a largest-g subset. Exponential fiber-tail checks separately record empty fibers and fibers whose size is already smaller than s. Local source closures need not extend to E/H2; known exact E controls are outside H2; relaxed prime forests are not source-equation witnesses. Counts overlap. Finite caps are testing choices only, never theorem assumptions.',
        'counts': dict(sorted(COUNTS.items())), 'examples': EXAMPLES,
    }
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
