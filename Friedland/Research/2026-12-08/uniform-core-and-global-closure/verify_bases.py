"""Exact fixed bases for a symbolic bounded-cluster reduction, not extrapolation.

The g=3,4 integer tuples repeat the previously published core certificates.
The g=5 tuple uses the same predeclared generator without rank retries.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
from random import Random

BASE = Path(__file__).resolve().parent
PRIOR = BASE.parent / "full-proof-audit-and-two-arm-reconciliation/independent_check.py"
SHA = "6a5f0c90e52c05a16c0af100698ca3b76b7ce06dd91958bea504de969820f3c5"
assert hashlib.sha256(PRIOR.read_bytes()).hexdigest() == SHA
spec = importlib.util.spec_from_file_location("literal_base", PRIOR)
literal = importlib.util.module_from_spec(spec)
spec.loader.exec_module(literal)


def points_for(a):
    s, b, c = a // 2, 2 * a - 1, 3
    rng = Random(351277 + a)
    def vector(d):
        return [rng.randrange(1, 98) for _ in range(d)]
    points, kinds = [], []
    for group in range(s):
        for label in range(b):
            x = [0] * a
            x[2 * group:2 * group + 2] = [1, label + 1]
            points.append((x, vector(b), vector(c) if label == b - 1 else [0, 0, 0]))
            kinds.append("pure_full" if label == b - 1 else "C_only")
    for label in range(s):
        x = [0] * a
        for group in sorted({(label + j) % s for j in range(3)}):
            x[2 * group:2 * group + 2] = vector(2)
        points.append((x, vector(b), vector(c)))
        kinds.append("mixed_full")
    return points, kinds


def main():
    results = []
    old = json.loads((BASE.parent / "actual-two-block-completion/CORE_CHECK.json").read_text())
    for a in (6, 8, 10):
        b, c = 2 * a - 1, 3
        points, kinds = points_for(a)
        assert len(points) == a * a and kinds.count("C_only") == a * (a - 1)
        matrix = literal.tangent_columns(a, b, c, points)
        width, ambient = a + b + c, a * b * c
        partial_cols, full_cols = [], []
        for i, kind in enumerate(kinds):
            for j in range(width):
                take_full = kind != "C_only" or j >= a + b
                take_partial = take_full and (kind != "mixed_full" or j < a)
                if take_partial:
                    partial_cols.append(i * width + j)
                if take_full:
                    full_cols.append(i * width + j)
        digest = hashlib.sha256(json.dumps(points, separators=(",", ":")).encode()).hexdigest()
        for prime in (1009, 1013):
            partial = literal.rank(matrix[:, partial_cols], prime)
            final = literal.rank(matrix[:, full_cols], prime)
            row = {"a": a, "g": a // 2, "b": b, "c_core": c, "prime": prime,
                   "full_labels": a, "C_only_pairs": a * (a - 1),
                   "partial_rank": partial, "expected_partial_rank": ambient - a * a,
                   "full_rank": final, "ambient": ambient,
                   "integer_factors_sha256": digest}
            results.append(row)
            if a in (6, 8):
                previous = next(v for v in old["checks"] if v["a"] == a and v["prime"] == prime)
                assert digest == previous["integer_factors_sha256"]
                assert (partial, final) == (previous["partial_rank"], previous["full_rank"])
    passed = all(r["partial_rank"] == r["expected_partial_rank"] and r["full_rank"] == r["ambient"] for r in results)
    report = {"status": "PASS" if passed else "FAIL", "rank_dependent_retries": 0,
              "same_integer_factors_at_both_primes": True, "prior_code_sha256": SHA,
              "scope": "only bases g3,g4,g5; uniform theorem requires the separate proved growth and gluing",
              "checks": results, "full_conjecture_proved": False}
    (BASE / "BASE_VERIFICATION.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))
    if not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
