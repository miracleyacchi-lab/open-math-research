"""Exact finite controls for the all-dimensional proof in the companion note.

The proof does not depend on an exhaustive partition list or on this bounded
range of integers. These controls check the derived constants, the congruence
rounding, the actual tail slots, the exceptional L=3 coefficient, and the
degree interval used by the symbolic support argument.
"""

from collections import Counter
from math import isqrt
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent


def cap(rho):
    return min((1 + isqrt(4 * rho - 3)) // 2, (rho - 14) // 3)


def partitions(n, upper=None):
    if n == 0:
        yield ()
        return
    if upper is None:
        upper = n
    for head in range(min(n, upper), 0, -1):
        for rest in partitions(n - head, head):
            yield (head,) + rest


def transpose(lam):
    return tuple(sum(row > col for row in lam) for col in range(lam[0]))


def check_assignment(rho, lam):
    n = sum(lam)
    if max(lam[0], len(lam)) > rho:
        return None
    if lam[0] < n - rho + 1:
        lam = transpose(lam)
    w = lam[0]
    assert w >= n - rho + 1
    bs = [0]
    for length in lam[1:]:
        bs.append(bs[-1] + length)
    shift = int(w == rho)
    bs = [b + shift for b in bs]
    zs = [rho - 1 - col for col in range(w)]
    assert len(set(bs)) == len(bs) and min(bs) >= 0 and max(bs) < rho
    assert len(set(zs)) == w and min(zs) >= 0 and max(zs) < rho
    s = rho + 1
    a = 2 * rho + 3
    degrees = []
    used_l3 = 0
    for row, length in enumerate(lam):
        for col in range(length):
            b, L = bs[row], 3 + zs[col]
            p = s + 1 + b
            assert s + 1 <= p <= 2 * s - 1 and 3 <= L <= s + 1
            N = p + L - 2
            assert s + 2 <= N <= 3 * s - 2
            c = (L + (b % 2)) // 2 - 1
            if L == 3:
                used_l3 += 1
                assert row == 0 and b == 1
            if N <= a - 2:
                assert c > 0
            elif N >= a:
                assert s // 2 - b // 2 > 0
            degrees.append(N)
    assert used_l3 == shift
    assert len(set(degrees)) == n
    A = a - w + shift
    assert sorted(degrees) == list(range(A, A + n))
    assert A <= a - 1 <= A + n - 1
    max_low = A + n - a
    gap = A - max_low - 1
    assert gap == a - n - 1 and gap >= 0
    return shift


def main():
    counts = Counter()
    sample_caps = []
    for rho in range(23, 200001):
        T = cap(rho)
        assert T >= 3 and T * (T - 1) < rho and 3 * T + 13 < rho
        assert not ((T + 1) * T < rho and 3 * (T + 1) + 13 < rho)
        a, s = 2 * rho + 3, rho + 1
        G = rho + T - ((a + rho + T) % 4)
        assert 0 < G <= rho + T and (a + G) % 4 == 0
        assert G >= rho + (s % 4)
        assert 5 * (rho + T) < 3 * a
        assert T + 1 <= rho - 1 and rho + T < 2 * rho
        assert 3 * T + 5 < a
        assert 2 * (T + 8) < rho + 3 - T
        assert 4 * (2 * T + 7) < 3 * rho + 2
        assert s * (2 * s - 1) * (s - 1) > 2 * s
        counts['cap_and_uniform_inequality_cases'] += 1
        if a in (49, 57, 65, 99, 117, 201, 1001, 10001):
            sample_caps.append({'a': a, 'rho': rho, 'T': T, 'G': G,
                                'old_G': rho + (s % 4)})
        if rho <= 2000:
            for gamma in range(rho - 1, G + 1):
                if (a + gamma) % 4:
                    continue
                k = (a + gamma) // 4
                ell = gamma - rho + 2
                assert a - k >= gamma
                assert gamma + ell + 6 < 2 * k
                assert 2 * ell + 3 < k
                counts['new_range_admissible_gamma_cases'] += 1
        if rho >= 37:
            # The largest possible integer t controls every stripe inequality.
            t = (rho + 9) // 5
            gamma = rho + t
            assert gamma < 2 * s - 1 and 5 * gamma <= 3 * a
            assert t <= rho - 1 and 3 * t - 1 < a
            assert 3 * t + 9 < rho and 7 * t + 13 < 3 * rho
            counts['linear_stripe_cap_cases'] += 1

    for rho in range(23, 31):
        T = cap(rho)
        for n in range(rho - 1, rho + T + 1):
            for lam in partitions(n):
                shifted = check_assignment(rho, lam)
                if shifted is not None:
                    counts['valid_ferrers_assignments'] += 1
                    counts['full_width_shifted_assignments'] += shifted

    path = HERE / 'SQRT_SURPLUS_UNIVERSAL_DETECTORS.md'
    output = {
        'status': 'PASS',
        'scope': 'Exact finite controls; the companion mathematical proof supplies the infinite range.',
        'counts': dict(counts),
        'cap_rho_range': [23, 200000],
        'partition_rho_range': [23, 30],
        'sample_caps': sample_caps,
        'proof_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
    }
    (HERE / 'SQRT_SURPLUS_CHECKS.json').write_text(json.dumps(output, indent=2) + '\n')
    print(json.dumps(output, indent=2))


if __name__ == '__main__':
    main()
