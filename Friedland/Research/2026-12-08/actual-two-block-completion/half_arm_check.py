"""Literal three-arm controls for the proved one-sided promotion formula.

All factors are fixed integer tuples, identical at both primes.  The older
independent scalar-loop assembler and reversed-pivot elimination are pinned
by SHA256.  No numerical rank resampling and no saved matrix payloads.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
from random import Random

BASE = Path(__file__).resolve().parent
PRIOR = BASE.parent / "full-proof-audit-and-two-arm-reconciliation/independent_check.py"
PRIOR_SHA = "6a5f0c90e52c05a16c0af100698ca3b76b7ce06dd91958bea504de969820f3c5"
assert hashlib.sha256(PRIOR.read_bytes()).hexdigest() == PRIOR_SHA
spec = importlib.util.spec_from_file_location("literal_prior", PRIOR)
literal = importlib.util.module_from_spec(spec)
spec.loader.exec_module(literal)


def dimensions(b, c, t, external):
    n, q = 2 * b - t, c - t
    before = max(0, (n * q - 2 * external) if n >= 2 else q - external)
    if n >= 3:
        half = max(0, (n - 1) * q - 2 * external + 1)
    elif n == 2:
        half = max(0, q - external)
    else:
        half = 0
    if q <= 1 or n <= 1:
        full = 0
    elif n == 2:
        full = max(0, q - external)
    else:
        full = max(0, (n - 1) * (q - 1) - 2 * (external - 1))
    return before, half, full


def main():
    rows, failures, baseline_specializations = [], [], []
    checks = 0
    for b in range(2, 8):
        own_counts = sorted({b, min(b + 1, 2 * b - 1), 2 * b - 2, 2 * b - 1})
        for t in own_counts:
            for q in (1, 3, 4):
                c, n = t + q, 2 * b - t
                threshold = ((n - 1) * q + 2) // 2 if n >= 3 else q
                external_counts = sorted({1, max(1, threshold - 1), max(1, threshold), threshold + 1})
                rng = Random(93201 + 1000 * b + 31 * t + q)
                def vec(d):
                    return [rng.randrange(1, 98) for _ in range(d)]
                points = [(vec(2), vec(b), vec(c)) for _ in range(t + max(external_counts))]
                coincident = [(i, j) for i in range(t) for j in range(i + 1, t)
                              if points[i][0][0] * points[j][0][1] == points[j][0][0] * points[i][0][1]]
                matrix = literal.tangent_columns(2, b, c, points)
                width, ambient = 2 + b + c, 2 * b * c
                record = {"b": b, "c": c, "t": t, "E": external_counts,
                          "factors_sha256": hashlib.sha256(json.dumps(points, separators=(",", ":")).encode()).hexdigest(),
                          "expected_coranks": [], "actual_coranks": {}}
                for prime in (1009, 1013):
                    values = []
                    for external in external_counts:
                        cols = list(range(t * width))
                        cols += [i * width + j for i in range(t, t + external) for j in range(2)]
                        half_cols = cols + list(range(t * width + 2 + b, (t + 1) * width))
                        full_cols = half_cols + list(range(t * width + 2, t * width + 2 + b))
                        actual = tuple(ambient - literal.rank(matrix[:, subset], prime)
                                       for subset in (cols, half_cols, full_cols))
                        expected = dimensions(b, c, t, external)
                        values.append(actual)
                        checks += 1
                        if prime == 1009:
                            record["expected_coranks"].append(expected)
                        if actual[1:] != expected[1:] or actual[0] < expected[0]:
                            failures.append({"b": b, "c": c, "t": t, "E": external,
                                             "prime": prime, "actual": actual, "expected": expected})
                        elif actual[0] != expected[0]:
                            # The first run retained six baseline rank losses at one
                            # fixed integer tuple with exactly equal own directions.
                            # Both the new half-arm formula and full promotion still
                            # attained their claimed ranks.  Keep the tuple and its
                            # failures; do not replace it with a rank-selected sample.
                            baseline_specializations.append({"b": b, "c": c, "t": t,
                                "E": external, "prime": prime, "actual": actual,
                                "generic_coranks": expected, "coincident_own_directions": coincident})
                            if not coincident:
                                failures.append({"unexplained_baseline_specialization": baseline_specializations[-1]})
                    record["actual_coranks"][str(prime)] = values
                rows.append(record)
    report = {"status": "FAIL" if failures else "PASS_WITH_RECORDED_BASELINE_SPECIALIZATIONS", "literal_systems": checks,
              "rank_computations": 3 * checks, "shape_count": len(rows),
              "rank_dependent_retries": 0, "primes": [1009, 1013],
              "same_integer_factors_at_both_primes": True, "prior_code_sha256": PRIOR_SHA,
              "scope": "finite controls of a symbolic generic-rank theorem, not extrapolation",
              "initial_run": "Six old baseline mismatches were reported as FAIL; diagnosed exact repeated first directions, with no factor change or resampling.",
              "new_half_arm_mismatches": [f for f in failures if "actual" in f and f["actual"][1] != f["expected"][1]],
              "baseline_specializations": baseline_specializations,
              "failures": failures, "shapes": rows, "full_conjecture_proved": False}
    (BASE / "HALF_ARM_CHECK.json").write_text(json.dumps(report, separators=(",", ":")) + "\n")
    print(json.dumps({key: report[key] for key in ("status", "literal_systems", "rank_computations", "shape_count", "rank_dependent_retries", "new_half_arm_mismatches", "baseline_specializations", "failures")}))
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
