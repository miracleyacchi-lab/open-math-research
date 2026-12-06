"""Partial source certificates and odd-multiple inheritance for Erdos 1052.

The full-source comparison builder is adapted from this agent's earlier
source_chain_probe.py. The supplier-certificate validator, order-trigger code,
and partial-abundance filter are new; no parent audit is imported.

All reported arithmetic is integer/Fraction arithmetic. Trial division certifies
the primes used in the finite certificates. The optional progression scan is
finite evidence only and is not a complete factorization of 2**2173610 + 1.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import argparse
import hashlib
import json
import platform
import time

import sympy

COUNTS = Counter()


def v2(value):
    assert value > 0
    return (value & -value).bit_length() - 1


def vp(value, prime):
    assert value > 0 and prime > 1
    result = 0
    while value % prime == 0:
        value //= prime
        result += 1
    return result


@lru_cache(None)
def prime_exact(value):
    """Elementary deterministic certificate for the finite values used here."""
    if value < 2:
        return False
    if value % 2 == 0:
        return value == 2
    return not any(value % d == 0 for d in range(3, isqrt(value) + 1, 2))


@lru_cache(None)
def factor(value):
    # Factor discovery reuses the earlier probe's approach. The product and each
    # returned prime are independently checked by exact trial division here.
    result = {int(p): int(e) for p, e in sympy.factorint(value).items()}
    assert prod(p ** e for p, e in result.items()) == value
    assert all(e >= 1 and prime_exact(p) for p, e in result.items())
    return result


@lru_cache(None)
def order_prime_power(prime, exponent=1, beta=2):
    assert prime_exact(prime) and prime > 2 and gcd(prime, beta) == 1
    assert exponent >= 1
    modulus = prime ** exponent
    order = (prime - 1) * prime ** (exponent - 1)
    for divisor in factor(order):
        while order % divisor == 0 and pow(beta, order // divisor, modulus) == 1:
            order //= divisor
    assert pow(beta, order, modulus) == 1
    assert all(pow(beta, order // divisor, modulus) != 1 for divisor in factor(order))
    return order


def root_trigger(root_powers, beta=2):
    """Least index forcing all root prime powers, or None if incompatible.

    When compatible, the full set of indices is trigger * positive odd integers.
    """
    assert root_powers
    data = []
    for prime, exponent in sorted(root_powers.items()):
        assert prime not in (2, 5) and exponent >= 1
        order = order_prime_power(prime, exponent, beta)
        if order % 2:
            return None
        minimum = order // 2
        assert pow(beta, minimum, prime ** exponent) == prime ** exponent - 1
        data.append(dict(prime=prime, multiplicity=exponent, order=order,
                         minimum_index=minimum, index_v2=v2(minimum)))
    if len({item['index_v2'] for item in data}) != 1:
        return None
    trigger = lcm(*(item['minimum_index'] for item in data))
    assert all(trigger % item['minimum_index'] == 0 and
               (trigger // item['minimum_index']) % 2 == 1 for item in data)
    return dict(minimum_trigger=trigger, index_v2=v2(trigger), roots=data)


def partial_certificate(n, root_powers, rows, beta=2):
    """Validate only explicitly supplied forced roots/rows; no full Q is built."""
    assert n >= 1 and beta == 2
    trigger = root_trigger(root_powers, beta)
    if trigger is None:
        raise ValueError('incompatible_root_orders')
    least = trigger['minimum_trigger']
    if n % least or (n // least) % 2 == 0:
        raise ValueError('index_not_in_trigger_class')
    for p, exponent in root_powers.items():
        modulus = p ** exponent
        if pow(beta, n, modulus) != modulus - 1:
            raise ValueError('root_divisibility_failed')

    suppliers = defaultdict(dict)
    for p, exponent in root_powers.items():
        suppliers[p]['source'] = exponent
    forced = set(root_powers)
    queue = list(forced)
    processed = set()
    while queue:
        p = queue.pop()
        if p in processed:
            continue
        processed.add(p)
        if p not in rows:
            continue
        row = rows[p]
        assert prime_exact(p) and p not in (2, 5)
        assert all(prime_exact(q) and e >= 1 for q, e in row.items())
        assert prod(q ** e for q, e in row.items()) == p + 1
        for q, exponent in row.items():
            if q in (2, 5):
                continue
            assert q < p
            suppliers[q][str(p)] = exponent
            forced.add(q)
            queue.append(q)
    if set(rows) - forced:
        raise ValueError('unforced_row_supplied')
    conflicts = [dict(prime=q, suppliers=events)
                 for q, events in sorted(suppliers.items())
                 if sum(events.values()) >= 2]
    # Smooth primes 2 and 5 never appear in this uniqueness test.
    assert all(item['prime'] not in (2, 5) for item in conflicts)
    abundance = prod((Fraction(p + 1, p) for p in sorted(forced)), start=Fraction(1))
    direct_five = 1 + vp(n // 2, 5) if n % 4 == 2 else 0
    known_row_five = sum(row.get(5, 0) for p, row in rows.items() if p in forced)
    COUNTS['partial_certificate_checks'] += 1
    return dict(n=n, trigger=trigger, forced_vertices=sorted(forced),
                unexpanded_vertices=sorted(forced - set(rows)),
                ordinary_conflicts=conflicts,
                partial_abundance=[abundance.numerator, abundance.denominator],
                direct_five_charge=direct_five,
                known_row_five_charge=known_row_five,
                cross_charge_lower_bound=direct_five + known_row_five,
                status='ordinary_conflict' if conflicts else 'no_conflict_in_supplied_part')


def complete_rows_from_roots(root_powers):
    """Discover full finite root closure, retaining multiplicity in each row."""
    rows = {}
    todo = list(root_powers)
    while todo:
        p = todo.pop()
        if p in rows:
            continue
        rows[p] = factor(p + 1)
        todo.extend(q for q in rows[p] if q not in (2, 5))
    return rows


def legacy_source_admissibility(n):
    """Earlier source builder adapted solely as an independent small comparison.

    Its recursive seen-set rejection differs from the new supplier-map validator.
    Complete source admission remains separate from a partial certificate pass.
    """
    q = 2 ** n + 1
    source_factors = factor(q)
    roots = sorted(p for p in source_factors if p not in (2, 5))
    if any(source_factors[p] > 1 for p in roots):
        return 'repeated_source_ordinary_factor'
    seen = set()
    rows = {}

    def visit(p):
        if p in seen:
            raise ValueError('ordinary_collision')
        seen.add(p)
        row = factor(p + 1)
        rows[p] = row
        children = sorted(r for r in row if r not in (2, 5))
        if any(row[r] > 1 for r in children):
            raise ValueError('repeated_row_ordinary_factor')
        for child in children:
            visit(child)

    try:
        for p in roots:
            visit(p)
    except ValueError as exc:
        return str(exc)
    own = sum(row.get(2, 0) for row in rows.values())
    cross = source_factors.get(5, 0) + sum(row.get(5, 0) for row in rows.values())
    d = n - own
    if d < 1 or not 2 ** d < 5 ** cross < 2 ** (d + 1):
        return 'source_transfer_interval'
    abundance = prod((Fraction(p + 1, p) for p in seen), start=Fraction(1))
    assert Fraction(5 ** cross, 2 ** d) == Fraction(q, 2 ** n) * abundance
    return 'admitted_single_source'


def hereditary_cases():
    specifications = [
        ('source_square', 3, {3: 2}, []),
        ('row_square', 4, {17: 1}, [17]),
        ('source_and_child', 5, {3: 1, 11: 1}, [3, 11]),
        ('two_suppliers_of_seven', 30, {13: 1, 41: 1}, [13, 41, 3, 7]),
        ('forced_809', 606, {809: 1}, [809]),
        ('old_chain_43', 7, {3: 1, 43: 1}, [3, 11, 43]),
        ('old_chain_1531', 765, {3: 1, 1531: 1}, [3, 383, 1531]),
        ('old_chain_24571', 4095, {3: 1, 24571: 1}, [3, 6143, 24571]),
        ('old_pair_at_large_index', 34777770, {13: 1, 41: 1}, [13, 41, 3, 7]),
        ('trigger_50', 50, {101: 1}, [101, 17, 3]),
        ('trigger_70', 70, {29: 1, 41: 1}, [29, 41, 3, 7]),
        ('trigger_110', 110, {41: 1, 2113: 1}, [41, 2113, 151, 19, 3, 7]),
        ('trigger_410', 410, {41: 2}, []),
    ]
    records = []
    multipliers = list(range(1, 32, 2)) + [125]
    for name, n, roots, labels in specifications:
        rows = {p: factor(p + 1) for p in labels}
        record = partial_certificate(n, roots, rows)
        assert record['ordinary_conflicts']
        for u in multipliers:
            other = partial_certificate(n * u, roots, rows)
            assert other['ordinary_conflicts'] == record['ordinary_conflicts']
            assert other['trigger'] == record['trigger']
            COUNTS['odd_multiple_conflict_inheritance_checks'] += 1
        record.update(name=name, root_powers=roots, rows=rows,
                      tested_odd_multipliers=multipliers)
        records.append(record)
    return records


def root_order_pair_checks():
    roots = [p for p in range(3, 201, 2) if p != 5 and prime_exact(p)]
    summary = Counter()
    for p, q in combinations(roots, 2):
        op, oq = order_prime_power(p), order_prime_power(q)
        expected = op % 2 == 0 and oq % 2 == 0 and v2(op) == v2(oq)
        result = root_trigger({p: 1, q: 1})
        assert (result is not None) == expected
        if result is not None:
            base = result['minimum_trigger']
            for u in (1, 3, 5, 7):
                assert pow(2, base * u, p) == p - 1
                assert pow(2, base * u, q) == q - 1
                assert pow(2, 2 * base * u, p) == 1
                assert pow(2, 2 * base * u, q) == 1
                summary['compatible_pair_extension_checks'] += 1
            summary['compatible_pairs'] += 1
        else:
            for n in range(1, 129):
                assert not (pow(2, n, p) == p - 1 and pow(2, n, q) == q - 1)
                summary['incompatible_pair_finite_index_checks'] += 1
            summary['incompatible_pairs'] += 1
    COUNTS.update(summary)
    return dict(summary)


def small_source_comparison():
    records = []
    admitted = []
    for n in range(1, 41):
        f = factor(2 ** n + 1)
        roots = {p: e for p, e in f.items() if p not in (2, 5)}
        old = legacy_source_admissibility(n)
        if roots:
            record = partial_certificate(n, roots, complete_rows_from_roots(roots))
            conflict = bool(record['ordinary_conflicts'])
            expected = old in ('repeated_source_ordinary_factor', 'ordinary_collision',
                               'repeated_row_ordinary_factor')
            assert conflict == expected
        else:
            record = None
            assert old == 'admitted_single_source'
        if old == 'admitted_single_source':
            admitted.append(n)
        records.append(dict(n=n, full_source_status=old,
                            ordinary_conflict=bool(record and record['ordinary_conflicts'])))
        COUNTS['small_complete_source_comparisons'] += 1
    assert admitted == [2, 6, 10, 18, 22]
    return dict(range=[1, 40], admitted_single_sources=admitted, records=records)


def target_and_phase_filters(max_x=256):
    n = 2173610
    assert factor(n) == {2: 1, 5: 1, 217361: 1}
    roots = {41: 1, 13041661: 1}
    rows = complete_rows_from_roots(roots)
    record = partial_certificate(n, roots, rows)
    assert record['forced_vertices'] == [3, 7, 41, 199, 6520831, 13041661]
    assert record['ordinary_conflicts'] == []
    assert record['unexpanded_vertices'] == []
    assert record['cross_charge_lower_bound'] == 4
    assert record['trigger']['minimum_trigger'] == n
    f = Fraction(*record['partial_abundance'])
    f41 = Fraction(64, 41)
    f199 = Fraction(13107200, 13041661)
    assert f == f41 * f199 == Fraction(838860800, 534708101)
    gap = f - Fraction(25, 16)
    assert gap == Fraction(54070275, 8555329616) and gap > 0
    for p, expected in ((5, 2), (41, 1), (13041661, 1)):
        assert pow(2, n, p ** expected) == p ** expected - 1
        assert pow(2, n, p ** (expected + 1)) != p ** (expected + 1) - 1
        COUNTS['known_source_valuation_checks'] += 1
    allowed, excluded, extra = [], [], []
    specific = {}
    for x in range(4, max_x + 1):
        numerator = 5 ** x
        d = numerator.bit_length() - 1
        phase = Fraction(numerator, 2 ** d)
        assert 1 < phase < 2
        (allowed if phase > f else excluded).append(x)
        if phase > f:
            rest = 5 ** (x - 2)
            assert (rest.bit_length() - 1) + 4 == d
            normalized = Fraction(rest, 2 ** (d - 4))
            assert normalized == Fraction(16, 25) * phase
            assert 1 < normalized < Fraction(32, 25) < 2
            COUNTS['partial_abundance_no_carry_partition_checks'] += 1
        if phase > f41 and phase <= f:
            extra.append(x)
        if x in (4, 5, 6, 148):
            specific[x] = dict(d=d, phase=[phase.numerator, phase.denominator],
                               passes_f41=phase > f41, passes_full_partial=phase > f)
        COUNTS['partial_abundance_phase_checks'] += 1
    assert allowed[0] == 6 and extra == [148]
    # Repeated smooth 5 supply contributes charge but is not an ordinary collision.
    smooth_rows = complete_rows_from_roots({37: 1, 397: 1})
    smooth = partial_certificate(198, {37: 1, 397: 1}, smooth_rows)
    assert smooth['ordinary_conflicts'] == []
    assert smooth['known_row_five_charge'] == 3
    assert smooth['cross_charge_lower_bound'] == 4
    COUNTS['smooth_five_noncollision_controls'] += 1
    # A certificate valid at index 30 cannot be applied to the target index.
    try:
        partial_certificate(n, {13: 1, 41: 1}, complete_rows_from_roots({13: 1, 41: 1}))
    except ValueError as exc:
        assert str(exc) == 'index_not_in_trigger_class'
    else:
        raise AssertionError('invalid root trigger was accepted')
    COUNTS['inapplicable_trigger_negative_controls'] += 1
    try:
        partial_certificate(6, {13: 1}, {13: factor(14), 17: factor(18)})
    except ValueError as exc:
        assert str(exc) == 'unforced_row_supplied'
    else:
        raise AssertionError('an unforced row was accepted')
    COUNTS['unforced_row_negative_controls'] += 1
    record.update(root_powers=roots, rows=rows,
                  source_factorization='not_computed',
                  full_source_status='UNRESOLVED_BY_THIS_PROBE',
                  phase_filter=dict(range=[4, max_x], allowed=allowed, excluded=excluded,
                      extra_exclusions_over_f41=extra, first_allowed=6, exact_examples=specific),
                  three_part_witness=dict(partition=[1, 1, 'X-2'],
                      abundance_gap_above_25_over_16=[gap.numerator, gap.denominator],
                      conclusion='R2(X)>=3 for every phase-passing X>=4',
                      scope='Direct local abundance consequence; does not follow merely from excluding R2=2.'),
                  known_source_valuations={5: 2, 41: 1, 13041661: 1})
    return record, smooth


def progression_scan(k_max):
    n = 2173610
    step = 4 * 217361
    hits = []
    started = time.monotonic()
    for k in range(1, k_max + 1):
        p = step * k + 1
        if pow(2, n, p) != p - 1:
            continue
        # A fast screen avoids trial division on irrelevant composites. Every
        # reported prime is also checked by elementary trial division.
        if sympy.isprime(p):
            assert prime_exact(p)
            hits.append(dict(k=k, prime=p, row=factor(p + 1),
                             divides_smaller_packet=pow(2, 434722, p) == p - 1))
    assert hits == ([dict(k=15, prime=13041661, row={2: 1, 6520831: 1},
                         divides_smaller_packet=False)] if k_max >= 15 else [])
    return dict(k_range=[1, k_max], progression_step=step,
                progression_candidates_tested=k_max,
                upper_candidate=step * k_max + 1, prime_hits=hits,
                seconds=time.monotonic() - started,
                scope='Finite progression search only; no complete factorization or full-source admission claim.')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--scan-k', type=int, default=0,
                        help='Optional finite progression scan; recorded research run used 10000000.')
    args = parser.parse_args()
    assert 0 <= args.scan_k <= 10000000
    target, smooth = target_and_phase_filters()
    output = dict(status='PASS', python=platform.python_version(), sympy=sympy.__version__,
                  scope=__doc__.strip(), target=target, smooth_five_control=smooth,
                  hereditary_conflict_cases=hereditary_cases(),
                  order_pair_summary=root_order_pair_checks(),
                  small_complete_sources=small_source_comparison())
    output['counts'] = dict(COUNTS)
    output['script_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    destination = Path(__file__).with_suffix('.json')
    destination.write_text(json.dumps(output, ensure_ascii=False, indent=2, sort_keys=True) + '\n')
    summary = dict(status=output['status'], counts=output['counts'],
                   script_sha256=output['script_sha256'], output=str(destination))
    if args.scan_k:
        # An ordinary cheap rerun never overwrites the independently saved scan.
        scan = progression_scan(args.scan_k)
        receipt_path = Path(__file__).with_name(Path(__file__).stem + '_scan_receipt.json')
        receipt = dict(status='PASS', source_script_name=Path(__file__).name,
                       script_sha256=output['script_sha256'],
                       cheap_result_sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
                       command=['python', Path(__file__).name, '--scan-k', str(args.scan_k)],
                       python=platform.python_version(), sympy=sympy.__version__, scan=scan,
                       scope='Saved output of the opt-in finite progression scan; no full source factorization.')
        receipt_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2, sort_keys=True) + '\n')
        summary['scan_receipt'] = str(receipt_path)
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
