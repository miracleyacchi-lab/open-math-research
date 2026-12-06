#!/usr/bin/env python3
"""Exact regression checks for the path valuation theorem.

Standard library only; no imported prior checker or downloaded program.
Random choices have a fixed seed. Exhaustive ranges and constructed spectrum
witnesses test finite cases only. The universal argument is in PROOF.md.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
import platform
import random
from collections import Counter
from pathlib import Path


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def labels(q, cs, hs):
    ps = [q]
    for c, h in zip(cs, hs, strict=True):
        ps.append((ps[-1] * c << h) - 1)
    return ps


def envelope(q, cs, a=1, b=1):
    assert q >= 3 and q % 2 and 1 <= b <= a and a % 2 and b % 2
    ts = [0] * len(cs)
    aa, bb = a, b
    stages = []
    for i in reversed(range(len(cs))):
        t = v2(aa + bb)
        ts[i] = t
        stages.append((i, aa, bb, t))
        aa, bb = aa * cs[i], (aa + bb) >> t
        assert aa % 2 and bb % 2 and 1 <= bb <= aa
    residual = aa * q - bb
    assert residual > 0 and residual % 2 == 0
    return ts, sum(ts), sum(ts) + v2(residual), residual, stages


def predicted(hs, ts, maximum):
    so_far = 0
    for h, t in zip(reversed(hs), reversed(ts), strict=True):
        if h != t:
            return so_far + min(h, t)
        so_far += t
    return maximum


def threshold(hs, ts, residual, target):
    for h, t in zip(reversed(hs), reversed(ts), strict=True):
        if target <= t:
            return h >= target
        if h != t:
            return False
        target -= t
    return target <= v2(residual)


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, math.isqrt(n) + 1, 2))


def spectrum_witness(ts, target):
    hs = [1] * len(ts)
    remaining = target
    for i in reversed(range(len(ts))):
        t = ts[i]
        if remaining > t:
            hs[i] = t
            remaining -= t
        else:
            hs[i] = remaining if remaining < t else t + 1
            return hs
    raise AssertionError('target outside the noncritical spectrum')


def run():
    count = Counter()
    examples = []

    def family(q, cs, a, b, vectors, tag):
        ts, sigma, maximum, residual, stages = envelope(q, cs, a, b)
        bound = (1 << len(cs)) * a ** (len(cs) + 1) * q
        for i, c in enumerate(cs, 1):
            bound *= c ** i
        critical_labels = labels(q, cs, ts)
        assert v2(a * critical_labels[-1] - b) == maximum
        count['families'] += 1
        count['families_' + tag] += 1
        count['critical_maxima'] += 1
        assert (1 << maximum) < bound
        for target in range(1, sigma + 1):
            hs = spectrum_witness(ts, target)
            got = v2(a * labels(q, cs, hs)[-1] - b)
            assert got == target and list(hs) != ts
            count['constructed_spectrum_witnesses'] += 1
        for hs in vectors:
            ps = labels(q, cs, hs)
            got = v2(a * ps[-1] - b)
            assert got == predicted(hs, ts, maximum)
            assert (got == maximum) == (list(hs) == ts)
            assert got <= sigma or got == maximum
            assert (1 << got) < bound
            count['evaluated_vectors'] += 1
            count['vectors_' + tag] += 1
            if list(hs) != ts:
                count['noncritical_vectors'] += 1
            for target in range(1, maximum + 3):
                assert threshold(hs, ts, residual, target) == (got >= target)
                count['threshold_checks'] += 1
            if a == b == 1 and max(ps) <= 100000 and all(prime(p) for p in ps):
                count['small_prime_paths'] += 1
                if not all(prime(p) for p in critical_labels):
                    assert got <= sigma
                    count['prime_paths_with_forbidden_maximum'] += 1
        if maximum > sigma + 1 and len(examples) < 8:
            examples.append(dict(q=q, C=cs, A=a, B=b, critical=ts,
                                 sigma=sigma, maximum=maximum,
                                 residual=residual,
                                 omitted_levels=list(range(sigma + 1, maximum))))

    # Finite exhaustive box, including general A,B and the m=0 boundary.
    for q in (3, 7, 17):
        for m in range(3):
            for cs in itertools.product((1, 3, 5), repeat=m):
                for a, b in ((1, 1), (3, 1), (5, 3), (7, 7)):
                    family(q, list(cs), a, b,
                           itertools.product(range(1, 7), repeat=m), 'box')

    # Variable-depth cases exercise indexing and threshold recursion.
    rng = random.Random(105220261206)
    for _ in range(160):
        q = rng.randrange(3, 100, 2)
        cs = [rng.randrange(1, 32, 2) for _ in range(rng.randrange(0, 9))]
        a = rng.randrange(1, 32, 2)
        b = rng.randrange(1, a + 1, 2)
        ts, *_ = envelope(q, cs, a, b)
        vectors = [ts] + [[rng.randrange(1, 20) for _ in cs] for _ in range(8)]
        family(q, cs, a, b, vectors, 'seeded')

    # A large exponent is a regression of the first-mismatch stopping rule.
    family(7, [3, 1, 5], 1, 1, [[100000, 1, 1], [1, 100000, 1]], 'large_exponent')

    # The critical path can be composite even when other prime paths exist.
    cs = [1, 1]
    ts, sigma, maximum, *_ = envelope(7, cs)
    assert labels(7, cs, ts) == [7, 13, 25]
    assert (sigma, maximum) == (2, 3)
    assert labels(7, cs, [1, 3]) == [7, 13, 103]
    assert all(prime(p) for p in (7, 13, 103))

    # A nontrivial spectrum gap and a sharp ordinary-prime bound in E(18,4).
    sharp_ts, sharp_sigma, sharp_max, *_ = envelope(3, [1, 5])
    assert (sharp_ts, sharp_sigma, sharp_max) == ([1, 1], 2, 4)
    assert labels(3, [1, 5], sharp_ts) == [3, 5, 49]
    assert labels(3, [1, 5], [2, 1]) == [3, 11, 109]
    assert v2(109 - 1) == sharp_sigma
    known_p = [3, 7, 11, 13, 19, 37, 79, 109, 157, 313]
    assert all(prime(p) for p in known_p)
    assert (2**18+1)*(5**4+1)*math.prod(p+1 for p in known_p) == 2**19*5**4*math.prod(known_p)
    assert 2**18+1 == 5*13*37*109
    count['sharp_known_E_boundary_controls'] += 1

    # Check the source-order necessary inequalities independently on all
    # odd primes <=2000. n=ord_p(2)/2 is the least exponent with 2^n=-1.
    source_controls = []
    for p in range(3, 2001, 2):
        if not prime(p):
            continue
        order, residue = 1, 2 % p
        while residue != 1:
            residue = 2 * residue % p
            order += 1
        if order % 2:
            continue
        n = order // 2
        assert pow(2, n, p) == p - 1
        k, root_val = v2(n), v2(p - 1)
        assert k + 1 <= root_val
        if k >= 2:
            assert k + 2 <= root_val
            count['high_dyadic_source_controls'] += 1
        assert v2(p + 1) <= 2
        if n % 2 == 0:
            assert v2(p + 1) == 1
        count['source_prime_controls'] += 1
        if len(source_controls) < 12:
            source_controls.append(dict(p=p, order=order, n=n, k=k, root_value=root_val))
    assert v2(3 - 1) == v2(1) + 1
    assert v2(5 - 1) == v2(2) + 1

    return dict(status='PASS', python=platform.python_version(),
                verification='Finite exact regressions, not a universal proof or H2 witnesses',
                implementation='stdlib, written independently of the other saved checkers',
                counts=dict(sorted(count.items())), isolated_gap_examples=examples,
                source_control_examples=source_controls,
                prime_boundary=dict(q=7, C=[1, 1], critical=[7, 13, 25],
                                    sigma=2, maximum=3, prime_path=[7, 13, 103]),
                sharp_source_boundary=dict(a=18, e=4, inside_H2=False,
                                           q=3, C=[1, 5], critical=[3, 5, 49],
                                           spectrum=[1, 2, 4], sigma=2,
                                           prime_path=[3, 11, 109], actual_value=2),
                script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__ == '__main__':
    result = run()
    output = Path(__file__).with_name('audit-result.json')
    output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'counts': result['counts'],
                      'result': str(output)}, ensure_ascii=False))
