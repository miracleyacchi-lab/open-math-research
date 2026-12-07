"""Exact scalar controls for the signed-turnover quantitative corollary.

These are rational inequalities and integer cutoffs, not actual source forests.
No qualifying E-pair or H2 witness is asserted.
"""
from fractions import Fraction
from pathlib import Path
import hashlib
import json


def f(sign, x):
    return 1 + sign * x + x * x / 2


def main():
    counts = dict(ratio_pairs=0, polynomial_identities=0, terminal_limits=0,
                  migration_splits=0, tail_cutoffs=0,
                  cutoff_equalities=0, qualifying_actual_E_pairs=0,
                  h2_witnesses=0)
    equality_example = None
    for m in range(6, 129):
        x = Fraction(1, 2 ** m)
        assert f(-1, x / 2) - (1 + x / 2) * f(-1, x) == x * x * (1 - 2 * x) / 8
        assert f(1, x) - (1 + x / 2) * f(1, x / 2) == x * x * (2 - x) / 16
        counts["polynomial_identities"] += 2
        for step in range(1, 33):
            xp = Fraction(1, 2 ** (m + step))
            assert f(-1, xp) / f(-1, x) >= 1 + x / 2
            assert f(1, x) / f(1, xp) >= 1 + x / 2
            counts["ratio_pairs"] += 1
        assert 1 / f(-1, x) > 1 + x
        assert f(1, x) > 1 + x
        counts["terminal_limits"] += 2
        for j in range(10):
            migration_excess = x * j / 50
            assert migration_excess < x / 5
            residual = (1 + x / 2) / (1 + migration_excess) - 1
            assert residual > x / 5
            counts["migration_splits"] += 1
        for transfer in range(2, 2 * m + 2):
            r = m + transfer + 6
            ell = r.bit_length()
            t = m + ell + 4
            assert Fraction(4 * (t + transfer + 2), 2 ** t) < x / 2
            assert 2 ** t <= 32 * r * 2 ** m
            counts["tail_cutoffs"] += 1
            if 2 ** t == 32 * r * 2 ** m:
                counts["cutoff_equalities"] += 1
                if equality_example is None:
                    equality_example = dict(m=m, X=transfer, R=r, ell=ell, t=t)
    assert equality_example == dict(m=6, X=4, R=16, ell=5, t=15)
    output = dict(status="PASS", counts=counts,
                  first_cutoff_equality=equality_example,
                  scope="Exact scalar regressions only; synthetic, not actual E-pairs",
                  source_theorem_proved_by_computation=False,
                  original_H2_solved=False, lean_verified=False,
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
