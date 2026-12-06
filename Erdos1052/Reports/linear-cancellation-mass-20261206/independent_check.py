"""Independent exact regressions for linear saturation and root-product packing.

Standard library only. No imports from the primary or previous audits.
Finite width/depth caps are enumeration choices, never theorem hypotheses.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import hashlib
import json
import platform
import random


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


def all_divisors(value):
    factors = trial_factor(value)
    answer = [1]
    for prime, exponent in factors.items():
        previous = tuple(answer)
        answer += [item * prime ** power
                   for power in range(1, exponent + 1) for item in previous]
    return answer


def valuation(value, prime):
    answer = 0
    while value % prime == 0:
        value //= prime
        answer += 1
    return answer


def is_prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


def build_prime_forest(root_labels):
    """Build rows by trial division, rejecting all ordinary collisions."""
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


def generated_integer_forest(rng, size):
    """Relaxed complete forests: labels may be composite or repeat."""
    parent = [None]
    for index in range(1, size):
        parent.append(None if rng.randrange(6) == 0 else rng.randrange(index))
    children = [[] for _ in parent]
    roots = []
    for index, ancestor in enumerate(parent):
        if ancestor is None:
            roots.append(index)
        else:
            children[ancestor].append(index)
    smooth, labels = [0] * size, [0] * size
    for index in range(size - 1, -1, -1):
        h, w = rng.randint(1, 4), rng.randint(0, 2)
        if not children[index] and h == 1 and w == 0:
            h = 2
        smooth[index] = 2 ** h * 5 ** w
        labels[index] = smooth[index] * prod(labels[q] for q in children[index]) - 1
    return labels, parent, children, smooth, roots


def candidate_mark_moduli(host):
    labels = host[0]
    values = [2 * label + 1 for label in labels]
    answer = {m for value in values for m in range(5, 102, 2) if value % m == 0}
    answer.update(values)
    answer.update(gcd(a, b) for a, b in combinations(values, 2))
    for value in values:
        if value <= 20001:
            answer.update(all_divisors(value))
    return sorted(m for m in answer if m >= 5 and m % 2)


def check_marked_forest(host, scope):
    labels, parent, children, smooth, roots = host
    size = len(labels)
    assert all(labels[i] + 1 == smooth[i] * prod(labels[j] for j in children[i])
               for i in range(size))
    subtree_mass = [0] * size
    for index in range(size - 1, -1, -1):
        subtree_mass[index] = smooth[index] * prod(subtree_mass[j] for j in children[index])
        assert subtree_mass[index] > labels[index]
    total_mass = prod(smooth)
    root_product = prod(labels[i] for i in roots)
    for modulus in candidate_mark_moduli(host):
        marks = {i for i, label in enumerate(labels) if (2 * label + 1) % modulus == 0}
        assert marks
        compressed_children = {i: [] for i in marks}
        compressed_roots = []
        for index in marks:
            ancestor = parent[index]
            while ancestor is not None and ancestor not in marks:
                ancestor = parent[ancestor]
            if ancestor is None:
                compressed_roots.append(index)
            else:
                compressed_children[ancestor].append(index)
        k, c = len(marks), len(compressed_roots)
        unit = (modulus - 1) // 2
        # Exact integer statement requested by the independent audit.
        assert (modulus - 1) ** (k + c) <= 2 ** (k + c) * root_product ** 2
        assert unit ** (k + c) <= root_product ** 2
        assert unit ** (k + c) < total_mass ** 2
        assert unit ** 3 >= modulus
        if gcd(modulus, 10) == 1:
            assert modulus >= 7 and unit ** 2 >= modulus
        assert prod(labels[i] for i in compressed_roots) <= root_product
        assert prod(subtree_mass[i] for i in compressed_roots) <= total_mass
        compressed_root_labels = [labels[i] for i in compressed_roots]
        if c >= 3 and len(set(compressed_root_labels)) == c:
            assert prod(compressed_root_labels) > modulus ** c
            COUNTS['distinct_marked_root_product_checks'] += 1
        unary = leaves = branches = 0
        for index, descendants in compressed_children.items():
            assert prod(labels[j] for j in descendants) <= labels[index]
            assert prod(subtree_mass[j] for j in descendants) <= subtree_mass[index]
            if len(descendants) == 0:
                leaves += 1
                assert labels[index] >= unit
            elif len(descendants) == 1:
                unary += 1
                q_index = descendants[0]
                reverse_path = [q_index]
                while reverse_path[-1] != index:
                    reverse_path.append(parent[reverse_path[-1]])
                path = list(reversed(reverse_path))
                multiplier, defect = 1, 0
                for position, node in enumerate(path[:-1]):
                    next_node = path[position + 1]
                    coefficient = smooth[node] * prod(labels[j] for j in children[node]
                                                      if j != next_node)
                    defect += multiplier
                    multiplier *= coefficient
                p, q = labels[index], labels[q_index]
                assert p == multiplier * q - defect
                assert 1 <= defect <= multiplier - 1
                assert (multiplier + 2 * defect - 1) % modulus == 0
                assert modulus <= 3 * multiplier - 3
                assert subtree_mass[index] >= multiplier * subtree_mass[q_index]
                assert p * p > unit * q * q
                COUNTS['compressed_unary_exact_checks'] += 1
            else:
                branches += 1
        assert branches <= leaves - c
        assert k + c <= unary + 2 * leaves
        COUNTS['marked_modulus_forests'] += 1
        COUNTS['root_product_inequalities'] += 1
        COUNTS['marked_vertex_occurrences'] += k
        if unary and 'nontrivial_marked_chain' not in EXAMPLES:
            EXAMPLES['nontrivial_marked_chain'] = {
                'scope': scope, 'roots': [labels[i] for i in roots],
                'modulus': modulus, 'marked_labels': [labels[i] for i in sorted(marks)],
                'compressed_roots': c, 'unary_vertices': unary,
                'lhs': str(unit ** (k + c)), 'root_product_squared': str(root_product ** 2),
            }
    COUNTS[scope + '_forests'] += 1


def ideal_masks(host):
    parent = host[1]
    for mask in range(1 << len(parent)):
        if all(not (mask >> i & 1) or ancestor is None or (mask >> ancestor & 1)
               for i, ancestor in enumerate(parent)):
            yield mask


def abundance(host):
    return prod((Fraction(p + 1, p) for p in host[0]), start=Fraction(1))


def possible_moduli(value):
    """All divisors for small t; small prime powers for larger t."""
    if value <= 2000000:
        return sorted(d for d in all_divisors(value) if d > 1)
    answer = set()
    for prime in range(3, 102, 2):
        if not is_prime(prime):
            continue
        power = prime
        while value % power == 0:
            answer.add(power)
            power *= prime
    return sorted(answer)


def check_cancellation_profile(host, beta, degree, transfer, scope, source_q=None):
    labels, parent, children, smooth, roots = host
    gamma = 7 - beta
    total_abundance = abundance(host)
    assert total_abundance < Fraction(gamma ** transfer, beta ** degree) < 2
    t = gamma ** transfer - beta ** degree
    beta_rows = [valuation(value, beta) for value in smooth]
    gamma_rows = [valuation(value, gamma) for value in smooth]
    assert transfer >= sum(gamma_rows)
    if source_q is not None:
        assert source_q % prod(labels[i] for i in roots) == 0
    data = {}
    all_moduli = set(possible_moduli(t))
    for label in labels:
        common = gcd(t, 2 * label + 1)
        if common > 1:
            all_moduli.add(common)
    for mask in ideal_masks(host):
        remaining = [i for i in range(len(labels)) if not (mask >> i & 1)]
        frontier = [i for i in remaining if parent[i] is None or (mask >> parent[i] & 1)]
        v = prod(smooth[i] for i in remaining)
        r = prod(labels[i] for i in frontier)
        h = sum(beta_rows[i] for i in remaining)
        w = sum(gamma_rows[i] for i in remaining)
        delta = v - r
        u = gamma ** (transfer - w) * r - beta ** (degree + h)
        assert u > 0 and delta >= 0
        cancellation = gcd(u, delta)
        assert t % cancellation == 0
        data[mask] = (frontier, cancellation)
    assert len({tuple(row[0]) for row in data.values()}) == len(data)
    saturated_bases = {modulus: [] for modulus in all_moduli if modulus >= 5}
    for base_mask, (frontier, _) in data.items():
        dimension = len(frontier)
        if dimension < 3:
            continue
        number = 1 << dimension
        cube = []
        for word in range(number):
            mask = base_mask
            for i, vertex in enumerate(frontier):
                if word >> i & 1:
                    mask |= 1 << vertex
            cube.append(data[mask][1])
        primes = [labels[i] for i in frontier]
        c_linear = gcd(t, *(2 * p + 1 for p in primes))
        e_common = gcd(*(lcm(abs(p - q), p + q + 1)
                         for p, q in combinations(primes, 2)))
        c_quadratic = gcd(t, e_common)
        assert c_quadratic % c_linear == 0
        for prime, exponent in trial_factor(c_quadratic).items():
            for level in range(1, exponent + 1):
                modulus = prime ** level
                if modulus < 5:
                    continue
                residue = primes[0] % modulus
                assert all(p % modulus in (residue, (-residue - 1) % modulus)
                           for p in primes)
                assert prod(labels[i] for i in roots) > modulus ** (dimension - 1)
                COUNTS['quadratic_prime_power_root_product_checks'] += 1
        if c_linear >= 5:
            assert prod(labels[i] for i in roots) > c_linear ** dimension
            COUNTS['linear_frontier_root_product_checks'] += 1
        actual = prod(cube)
        bound = t ** (number // 4) * c_quadratic ** (number // 8) * c_linear ** (number // 8)
        assert bound % actual == 0
        COUNTS['three_factor_divisibility_cubes'] += 1
        if c_linear < c_quadratic:
            COUNTS['strict_three_factor_improvements'] += 1
            if 'strict_three_factor' not in EXAMPLES:
                EXAMPLES['strict_three_factor'] = {
                    'scope': scope, 'beta': beta, 'degree': degree, 'transfer': transfer,
                    'frontier': primes, 't': str(t), 'c_linear': c_linear,
                    'c_quadratic': c_quadratic, 'actual_product': str(actual),
                }
        for modulus in all_moduli:
            support = [word for word, value in enumerate(cube) if value % modulus == 0]
            linear = all((2 * p + 1) % modulus == 0 for p in primes)
            assert len(support) <= number // 2
            if linear:
                assert len(support) in (0, number // 2)
            else:
                assert len(support) <= 3 * number // 8
            if len(support) == number // 2:
                assert linear
                assert len({word.bit_count() % 2 for word in support}) == 1
                if modulus >= 5:
                    saturated_bases[modulus].append(base_mask)
                    assert prod(labels[i] for i in roots) > modulus ** 3
                    COUNTS['cubic_saturation_exclusion_checks'] += 1
                    if 'nonempty_saturation' not in EXAMPLES:
                        EXAMPLES['nonempty_saturation'] = {
                            'scope': scope, 'beta': beta, 'degree': degree,
                            'transfer': transfer, 't': str(t), 'modulus': modulus,
                            'frontier': primes, 'support_masks': support,
                            'all_cancellation_factors': [str(value) for value in cube],
                        }
            if c_quadratic % modulus:
                assert len(support) <= number // 4
            if (source_q is not None and modulus >= 5
                    and len(trial_factor(modulus)) == 1
                    and modulus ** (dimension - 1) >= source_q):
                assert c_quadratic % modulus != 0
                assert len(support) <= number // 4
                COUNTS['actual_source_quadratic_threshold_checks'] += 1
            COUNTS['saturation_support_checks'] += 1
    for modulus, bases in saturated_bases.items():
        marked = {i for i, p in enumerate(labels) if (2 * p + 1) % modulus == 0}
        assert len(bases) <= 2 ** len(marked)
        assert all(set(data[base][0]) <= marked for base in bases)
        COUNTS['all_ideal_saturation_counts'] += 1
        COUNTS['nonempty_saturated_base_families'] += bool(bases)
    COUNTS[scope + '_cancellation_profiles'] += 1
    COUNTS['profile_ideals'] += len(data)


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


def main():
    prime_hosts = []
    for root in range(3, 3001, 2):
        if root == 5 or not is_prime(root):
            continue
        try:
            host = build_prime_forest((root,))
        except ValueError:
            COUNTS['rejected_prime_root_inputs'] += 1
            continue
        prime_hosts.append(host)
        check_marked_forest(host, 'complete_prime_tree')
    # Deterministic disjoint pairs sample branching between source components.
    for left, right in combinations(prime_hosts[:55], 2):
        if set(left[0]) & set(right[0]):
            continue
        host = build_prime_forest((left[0][0], right[0][0]))
        check_marked_forest(host, 'complete_prime_pair')
    rng = random.Random(105220261206)
    for _ in range(240):
        host = generated_integer_forest(rng, rng.randint(1, 28))
        check_marked_forest(host, 'relaxed_integer')
    # Every subset of six distinct complete prime leaves; not source witnesses.
    leaf_pool = (3, 7, 19, 31, 79, 127)
    for subset in range(1, 1 << len(leaf_pool)):
        host = build_prime_forest(tuple(p for i, p in enumerate(leaf_pool) if subset >> i & 1))
        for beta, degree, transfer in relaxed_targets(host):
            check_cancellation_profile(host, beta, degree, transfer, 'relaxed_prime')
    # Positive saturated three-cube and marked branch, both relaxed local data.
    positive_host = build_prime_forest((3, 31, 199))
    check_marked_forest(positive_host, 'positive_relaxed_saturation')
    check_cancellation_profile(positive_host, 2, 27, 12, 'positive_relaxed_saturation')
    check_marked_forest(build_prime_forest((1193,)), 'positive_marked_branch')
    # Locally admissible actual source closures, independently factored.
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
            check_marked_forest(host, 'local_source')
            check_cancellation_profile(host, beta, degree, transfer, 'local_source',
                                       source_q=beta ** exponent + 1)
    for a, e in ((2, 1), (6, 1), (18, 4)):
        binary, five = source_cache[2, a], source_cache[5, e]
        labels = binary[0] + five[0]
        assert len(set(labels)) == len(labels)
        assert ((2 ** a + 1) * (5 ** e + 1) * prod(p + 1 for p in labels)
                == 2 ** (a + 1) * 5 ** e * prod(labels))
        COUNTS['known_exact_E_controls_outside_H2'] += 1
    COUNTS['actual_source_quadratic_threshold_checks'] += 0
    result = {
        'status': 'PASS', 'python': platform.python_version(),
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope': 'Independent standard-library exact integer and Fraction checks. No primary-audit imports. Complete prime forests and relaxed integer forests are separate. Local source closures need not extend to E or H2. Known exact E controls are outside H2. Finite width/depth limits are enumeration choices only; finite regressions do not prove the universal theorems. Counts overlap.',
        'counts': dict(sorted(COUNTS.items())), 'examples': EXAMPLES,
    }
    target = Path(__file__).with_suffix('.json')
    target.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
