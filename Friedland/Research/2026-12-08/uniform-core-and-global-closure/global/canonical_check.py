"""Fixed diagnostics of a proposed canonical mixed-map target, not a proof."""
import hashlib
import importlib.util
import json
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parents[1] / "full-proof-audit-and-two-arm-reconciliation/independent_check.py"
assert hashlib.sha256(PRIOR.read_bytes()).hexdigest() == "6a5f0c90e52c05a16c0af100698ca3b76b7ce06dd91958bea504de969820f3c5"
spec = importlib.util.spec_from_file_location("canonical_literal", PRIOR)
literal = importlib.util.module_from_spec(spec)
spec.loader.exec_module(literal)

SHAPES = [(5, 8, 8), (5, 10, 11), (6, 6, 6), (6, 9, 13),
          (7, 7, 9), (7, 10, 10), (8, 9, 12), (9, 9, 9),
          (3, 3, 3), (3, 5, 5)]


def main():
    out = []
    for a, b, c in SHAPES:
        D, L = a + b + c - 2, a + b - 2
        r = (a * b * c + D - 1) // D
        q, R = divmod(r, c)
        p, odd = (c - 3 * (c % 2)) // 2, c % 2
        t = 2 * q + 2 * R // c
        k = R - p * (2 * R // c)
        H, sigma = a * b - r, r * D - a * b * c
        delta = p * max(0, 2 * H - L * t) + odd * max(0, 3 * H - 3 * L * q)
        rng = Random(71849 + 10000 * a + 100 * b + c)
        vector = lambda n: [rng.randrange(1, 98) for _ in range(n)]
        points, mixed = [], []
        for group in range(p):
            for j in range(t):
                x = [0] * c
                x[2 * group:2 * group + 2] = [1, j + 1]
                points.append((x, vector(a), vector(b)))
                mixed.append(False)
        if odd:
            for _ in range(3 * q):
                x = [0] * c
                x[c - 3:] = vector(3)
                points.append((x, vector(a), vector(b)))
                mixed.append(False)
        for _ in range(k):
            points.append((vector(c), vector(a), vector(b)))
            mixed.append(True)
        assert len(points) == r
        matrix = literal.tangent_columns(c, a, b, points)
        width, ambient = c + a + b, a * b * c
        cols = [i * width + j for i in range(r) for j in range(width)
                if not mixed[i] or j < c]
        digest = hashlib.sha256(json.dumps(points, separators=(",", ":")).encode()).hexdigest()
        for prime in (1009, 1013):
            base, full = literal.rank(matrix[:, cols], prime), literal.rank(matrix, prime)
            excluded = a == 3 and b == c and b % 2 == 1
            expected_full = ambient - int(excluded)
            assert base == ambient - delta, (a, b, c, prime, "baseline", base, ambient - delta)
            assert full == expected_full, (a, b, c, prime, "full", full, expected_full)
            row = {"shape": [a, b, c], "r": r, "q": q, "R": R, "k": k,
                   "delta": delta, "sigma": sigma, "prime": prime,
                   "partial_rank": base, "expected_partial_rank": ambient - delta,
                   "full_rank": full, "expected_full_rank": expected_full, "ambient": ambient,
                   "excluded_3_odd_odd": excluded,
                   "integer_factor_sha256": digest}
            out.append(row)
            print(json.dumps(row), flush=True)
    report = {"scope": "fixed diagnostics only; no uniform mixed-map theorem",
              "same_integer_factors_at_both_primes": True,
              "rank_dependent_retries": 0,
              "all_predicted_baseline_and_full_ranks_match": True, "checks": out}
    (HERE / "CANONICAL_CHECK.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
