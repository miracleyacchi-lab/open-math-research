"""Small literal controls of the exact three-column core; no extrapolation."""
import hashlib
import importlib.util
import json
from pathlib import Path
from random import Random

BASE = Path(__file__).resolve().parent
PRIOR = BASE.parent / "full-proof-audit-and-two-arm-reconciliation/independent_check.py"
SHA = "6a5f0c90e52c05a16c0af100698ca3b76b7ce06dd91958bea504de969820f3c5"
assert hashlib.sha256(PRIOR.read_bytes()).hexdigest() == SHA
spec = importlib.util.spec_from_file_location("literal_core", PRIOR)
literal = importlib.util.module_from_spec(spec)
spec.loader.exec_module(literal)


def main():
    results = []
    for a in (6, 8):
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
        assert len(points) == a * a
        assert kinds.count("C_only") == a * (a - 1)
        matrix = literal.tangent_columns(a, b, c, points)
        width, ambient = a + b + c, a * b * c
        base_cols, full_cols = [], []
        for i, kind in enumerate(kinds):
            for j in range(width):
                if kind == "C_only":
                    take_base = take_full = j >= a + b
                elif kind == "pure_full":
                    take_base = take_full = True
                else:
                    take_base, take_full = j < a, True
                if take_base:
                    base_cols.append(i * width + j)
                if take_full:
                    full_cols.append(i * width + j)
        digest = hashlib.sha256(json.dumps(points, separators=(",", ":")).encode()).hexdigest()
        for prime in (1009, 1013):
            partial = literal.rank(matrix[:, base_cols], prime)
            final = literal.rank(matrix[:, full_cols], prime)
            assert partial == ambient - a * a, (a, prime, partial)
            results.append({"a": a, "b": b, "c_core": c, "prime": prime,
                "full_labels": a, "C_only_pairs": a * (a - 1),
                "partial_rank": partial, "expected_partial_rank": ambient - a * a,
                "full_rank": final, "ambient": ambient,
                "core_is_full_at_this_tuple": final == ambient,
                "integer_factors_sha256": digest})
    report = {"scope": "four fixed finite core matrices, not a uniform theorem",
              "rank_dependent_retries": 0, "same_factors_at_both_primes": True,
              "prior_code_sha256": SHA, "checks": results,
              "all_four_full": all(row["core_is_full_at_this_tuple"] for row in results),
              "uniform_core_nonvanishing_proved": False, "full_conjecture_proved": False}
    (BASE / "CORE_CHECK.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
