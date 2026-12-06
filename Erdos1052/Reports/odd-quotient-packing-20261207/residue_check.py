"""Exact small replay of the mod-3 source and signed-factor restrictions.

Research date: 2026-12-07 JST. Standard library only; no primary audit import.
The supplier-map closure follows the earlier independent odd_order_probe.py;
trial factorization, character checks, and CRT controls are implemented here.
No large factor scan, complete large-source factorization, or prime/source
existence claim is made for the CRT residue representatives.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import hashlib
import json
import platform

COUNTS = Counter()


def vp(n, p):
    assert n > 0 and p >= 2
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


@lru_cache(None)
def factor(n):
    assert n >= 1
    remaining = n
    result = {}
    d = 2
    while d * d <= remaining:
        if remaining % d == 0:
            exponent = 0
            while remaining % d == 0:
                remaining //= d
                exponent += 1
            result[d] = exponent
        d = 3 if d == 2 else d + 2
    if remaining > 1:
        result[remaining] = 1
    assert prod(p ** e for p, e in result.items()) == n
    return result


def prime(n):
    return n >= 2 and factor(n) == {n: 1}


def chi2(n):
    assert n > 0 and n % 2
    return 1 if n % 8 in (1, 7) else -1


def chi_minus2(n):
    assert n > 0 and n % 2
    return 1 if n % 8 in (1, 3) else -1


def half(m, sign):
    assert m >= 1 and m % 2 and sign in (-1, 1)
    return 2 ** m + sign * 2 ** ((m + 1) // 2) + 1


def source(beta, n):
    """Full ordinary closure of a small source, without transfer/E admission."""
    value = beta ** n + 1
    fs = factor(value)
    roots = {p: e for p, e in fs.items() if p not in (2, 5)}
    rows = {}
    queue = list(roots)
    suppliers = defaultdict(dict)
    for p, e in roots.items():
        suppliers[p]['source'] = e
    while queue:
        p = queue.pop()
        if p in rows:
            continue
        rows[p] = factor(p + 1)
        for q, e in rows[p].items():
            if q not in (2, 5):
                assert q < p
                suppliers[q][str(p)] = e
                queue.append(q)
    conflicts = {p: events for p, events in suppliers.items() if sum(events.values()) > 1}
    return dict(beta=beta, exponent=n, value=value, factors=fs, roots=roots,
                rows=rows, conflicts=conflicts, ordinary_admissible=not conflicts)


def verify_source_residues(host):
    if not host['ordinary_admissible']:
        return
    beta, n = host['beta'], host['exponent']
    labels, roots = host['rows'], host['roots']
    bad = [p for p in labels if p % 3 == 2]
    bad_roots = [p for p in roots if p % 3 == 2]
    source_three = host['factors'].get(3, 0)
    row_three = sum(row.get(3, 0) for row in labels.values())
    assert source_three + row_three == (1 if 3 in labels else 0)
    assert len(bad) <= 1
    if n % 2:
        assert source_three == 1 and not bad
        assert n % 6 == 1
        assert all(p == 3 or p % 3 == 1 for p in labels)
        COUNTS['odd_source_residue_checks'] += 1
    if beta == 5:
        assert all(p == 3 or p % 3 == 1 for p in roots)
        COUNTS['five_source_root_residue_checks'] += 1
    elif n % 2 == 0:
        c = host['factors'].get(5, 0)
        assert len(bad_roots) == (1 - c % 2)
        COUNTS['even_binary_root_sign_checks'] += 1
        if n % 4 == 2:
            m = n // 2
            assert vp(m, 5) <= 1
            assert all(q == 5 or q % 8 in (1, 3) for q in factor(m))
            COUNTS['binary_split_prime_necessary_checks'] += 1
    COUNTS['admissible_source_residue_checks'] += 1


def small_sources():
    records = []
    legal = {'2': [], '5': []}
    for beta, bound in ((2, 40), (5, 12)):
        for n in range(1, bound + 1):
            host = source(beta, n)
            verify_source_residues(host)
            if host['ordinary_admissible']:
                legal[str(beta)].append(n)
            records.append(dict(beta=beta, n=n, ordinary_admissible=host['ordinary_admissible'],
                                roots=sorted(host['roots']), conflicts=host['conflicts']))
            COUNTS['small_source_profiles'] += 1
    return dict(ordinary_admissible_indices=legal, records=records,
                scope='Ordinary capacity only; no transfer interval or full exact-E claim.')


def signed_character_checks():
    bad_m = []
    for m in range(1, 256, 2):
        halves = {sgn: half(m, sgn) for sgn in (-1, 1)}
        assert halves[-1] * halves[1] == 2 ** (2 * m) + 1
        assert gcd(halves[-1], halves[1]) == 1
        c = 1 + vp(m, 5)
        charged = chi2(m)
        assert vp(halves[charged], 5) == c
        assert vp(halves[-charged], 5) == 0
        expected_s = (-1) ** ((m + 1) // 2)
        normalized = {sgn: halves[sgn] // 5 ** vp(halves[sgn], 5) for sgn in halves}
        assert normalized[-charged] % 3 == (-charged * expected_s) % 3
        assert normalized[charged] % 3 == (charged * expected_s * (-1) ** c) % 3
        if c % 2 and chi_minus2(m) == -1:
            assert normalized[-1] % 3 == normalized[1] % 3 == 2
            assert normalized[-1] > 1 and normalized[1] > 1
            bad_m.append(m)
            COUNTS['two_signed_root_sign_obstructions'] += 1
        if m % 5 == 0:
            sign_41 = chi2(m // 5)
            assert halves[sign_41] % 41 == 0
            assert sign_41 == -charged
            COUNTS['forty_one_in_uncharged_half_checks'] += 1
        COUNTS['signed_half_character_checks'] += 1
    forbidden_primes = []
    for q in range(3, 252, 2):
        if not prime(q) or q == 5:
            continue
        c = 1 + vp(q, 5)
        assert c == 1
        values = [half(q, sgn) // 5 ** vp(half(q, sgn), 5) for sgn in (-1, 1)]
        obstruction = all(v % 3 == 2 for v in values)
        assert obstruction == (q % 8 in (5, 7))
        if obstruction:
            forbidden_primes.append(q)
        COUNTS['prime_index_character_checks'] += 1
    assert [half(5, sgn) // 5 ** vp(half(5, sgn), 5) for sgn in (-1, 1)] == [1, 41]
    # Full-index signs alone are weaker than hereditary prime-index signs.
    assert chi_minus2(49) == 1 and 7 % 8 == 7
    assert half(7, -1) == 113 and half(7, 1) == 5 * 29
    assert 29 % 3 == 113 % 3 == 2
    assert pow(2, 98, 29) == 28 and pow(2, 98, 113) == 112
    return dict(odd_m_range=[1, 255], two_root_sign_obstruction_indices=bad_m,
                forbidden_prime_indices_through_251=forbidden_primes,
                q_five_exception=dict(normalized_halves=[1, 41], bad_root_count=1),
                hereditary_control=dict(m=49, aggregate_character=1, forbidden_divisor=7,
                                        forced_roots=[29, 113]))


def quotient_checks():
    for r in range(1, 32, 2):
        for k in range(1, 32, 2):
            quotients = {}
            for sign in (-1, 1):
                numerator = half(r * k, sign * chi2(k))
                denominator = half(r, sign)
                quotient, remainder = divmod(numerator, denominator)
                assert remainder == 0
                assert quotient % 3 == chi_minus2(k) % 3
                quotients[sign] = quotient
                COUNTS['signed_quotient_character_checks'] += 1
            assert gcd(quotients[-1], quotients[1]) == 1
            charged = chi2(r)
            assert vp(quotients[charged], 5) == vp(k, 5)
            assert vp(quotients[-charged], 5) == 0
            if vp(k, 5) % 2 == 0 and chi_minus2(k) == -1:
                normalized = [v // 5 ** vp(v, 5) for v in quotients.values()]
                assert all(v > 1 and v % 3 == 2 for v in normalized)
                COUNTS['signed_quotient_two_root_obstructions'] += 1
    return dict(r_odd_range=[1, 31], k_odd_range=[1, 31])


def exact_e_controls():
    cases = [(2, 1, [3]), (6, 1, [3, 7, 13]),
             (18, 4, [3, 7, 11, 13, 19, 37, 79, 109, 157, 313])]
    records = []
    for a, e, labels in cases:
        left = (2 ** a + 1) * (5 ** e + 1) * prod(p + 1 for p in labels)
        right = 2 ** (a + 1) * 5 ** e * prod(labels)
        assert left == right and all(prime(p) for p in labels)
        binary, five = source(2, a), source(5, e)
        assert binary['ordinary_admissible'] and five['ordinary_admissible']
        assert set(binary['rows']).isdisjoint(five['rows'])
        assert set(binary['rows']) | set(five['rows']) == set(labels)
        verify_source_residues(binary)
        verify_source_residues(five)
        source_three = vp(2 ** a + 1, 3) + vp(5 ** e + 1, 3)
        ordinary_three = sum(vp(p + 1, 3) for p in labels)
        assert source_three + ordinary_three == int(3 in labels)
        records.append(dict(a=a, e=e, bad_ordinary_primes=[p for p in labels if p % 3 == 2],
                            binary_bad_roots=[p for p in binary['roots'] if p % 3 == 2],
                            five_bad_roots=[p for p in five['roots'] if p % 3 == 2]))
        COUNTS['exact_E_controls_outside_H2'] += 1
    return records


def split_allowed_product(ell, target):
    assert prime(ell) and ell >= 5 and target % ell != 0
    a = next(x for x in range(1, ell) if x not in (ell - 1, (-target) % ell))
    b = target * pow(a, -1, ell) % ell
    assert a not in (0, ell - 1) and b not in (0, ell - 1)
    assert a * b % ell == target % ell
    return a, b


def crt(residues):
    modulus = prod(m for m, residue in residues)
    result = sum(residue * (modulus // m) * pow(modulus // m, -1, m)
                 for m, residue in residues) % modulus
    assert all(result % m == residue % m for m, residue in residues)
    return result, modulus


def finite_residue_obstruction_limit():
    for ell in range(5, 98, 2):
        if not prime(ell):
            continue
        for target in range(1, ell):
            split_allowed_product(ell, target)
            COUNTS['allowed_residue_two_factor_checks'] += 1
    old_primes = [3, 5, 7, 11, 13]
    m = prod(old_primes)
    q = 17  # q>5, q=1 mod8, and q is outside the fixed old-prime set.
    assert prime(q) and q % 8 in (1, 3) and gcd(q, m) == 1
    records = []
    for target in range(1, m):
        if target % 3 != 1 or gcd(target, m) != 1:
            continue
        for root_count in (2, 3):
            coordinates = [[] for _ in range(root_count)]
            for ell in old_primes:
                a, b = (1, 1) if ell == 3 else split_allowed_product(ell, target % ell)
                values = [a, b] + ([1] if root_count == 3 else [])
                for residues, value in zip(coordinates, values):
                    residues.append((ell, value))
            values = []
            for residues in coordinates:
                value, modulus = crt([(8, 5), (q, 1)] + residues)
                assert value % 8 == 5 and value % q == value % 3 == 1
                assert all(value % ell not in (0, ell - 1) for ell in old_primes)
                values.append(value)
            assert prod(values) % m == target
            assert prod(values) % 8 == (1 if root_count == 2 else 5)
            COUNTS['CRT_residue_family_checks'] += 1
            if len(records) < 4:
                records.append(dict(target_mod_old_product=target, root_count=root_count,
                                    formal_residue_representatives=values, common_modulus=modulus))
    return dict(old_primes=old_primes, escape_index_prime=q, examples=records,
                scope='Formal residue representatives only. No primality, exact odd order, source divisibility, or complete descendant realization is asserted. If one representative were prime, its class 5 mod8 would force v2(ord_p(2))=2.')


def retained_large_path():
    n = 2173610
    m = n // 2
    p = 13041661
    assert factor(m) == {5: 1, 217361: 1}
    assert 217361 % 8 == 1
    assert m % 8 == 5 and vp(m, 5) == 1
    sign_values = {sgn: (pow(2, m, p) + sgn * pow(2, (m + 1) // 2, p) + 1) % p
                   for sgn in (-1, 1)}
    assert sign_values[1] == 0 and sign_values[-1] != 0
    assert chi2(m) == -1  # Both known roots are in the uncharged plus half.
    assert (pow(2, m, 41) + pow(2, (m + 1) // 2, 41) + 1) % 41 == 0
    assert [x % 3 for x in (41, 13041661, 6520831, 199)] == [2, 1, 1, 1]
    known_source_factor = 25 * 41 * p
    remainder_mod7 = (pow(2, n, 7) + 1) * pow(known_source_factor, -1, 7) % 7
    assert remainder_mod7 == 6 and 2 * 3 % 7 == 6
    assert 2 not in (0, 6) and 3 not in (0, 6)
    COUNTS['retained_large_path_modular_controls'] += 1
    return dict(n=n, m=m, index_factorization=factor(m), index_character_passes=True,
                bad_ordinary_root_already_known=41,
                known_roots_in_plus_half=[41, p], charged_half_sign=-1,
                unknown_root_product_mod7=remainder_mod7,
                allowed_mod7_factorization=[2, 3],
                source_status='UNRESOLVED; the new residue conditions do not reject this source.')


def main():
    output = dict(status='PASS', research_date_jst='2026-12-07', python=platform.python_version(),
                  scope=__doc__.strip(), small_sources=small_sources(),
                  signed_halves=signed_character_checks(), signed_quotients=quotient_checks(),
                  known_exact_E=exact_e_controls(),
                  finite_residue_limit=finite_residue_obstruction_limit(),
                  retained_large_path=retained_large_path())
    output['counts'] = dict(COUNTS)
    output['script_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    target = Path(__file__).with_suffix('.json')
    target.write_text(json.dumps(output, indent=2, ensure_ascii=False, sort_keys=True) + '\n')
    print(json.dumps(dict(status='PASS', counts=output['counts'],
                         script_sha256=output['script_sha256'], output=str(target)), indent=2))


if __name__ == '__main__':
    main()
