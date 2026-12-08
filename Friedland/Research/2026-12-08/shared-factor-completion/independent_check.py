"""Independent small literal-Jacobian checks; general statements use proofs."""
import hashlib
import importlib.util
import json
from pathlib import Path
from random import Random

import numpy as np

BASE = Path(__file__).resolve().parent
PRIOR = BASE.parent / "full-proof-audit-and-two-arm-reconciliation/independent_check.py"
EXPECTED_PRIOR_SHA256 = "6a5f0c90e52c05a16c0af100698ca3b76b7ce06dd91958bea504de969820f3c5"
assert hashlib.sha256(PRIOR.read_bytes()).hexdigest() == EXPECTED_PRIOR_SHA256
spec = importlib.util.spec_from_file_location("prior_independent", PRIOR)
independent = importlib.util.module_from_spec(spec)
spec.loader.exec_module(independent)


def conic_control(h, prime):
    r, m = 3 * h, 2 * h
    rng = np.random.default_rng(12345 + prime + 97 * h)
    t = np.arange(1, r + 1, dtype=np.int64)
    p = rng.integers(0, prime, size=(r, h), dtype=np.int64)
    q = rng.integers(0, prime, size=(r, h), dtype=np.int64)
    points = [([1, int(t[i]), int(t[i]) ** 2],
               np.concatenate([p[i], t[i] * p[i]]).tolist(),
               np.concatenate([q[i], t[i] * q[i]]).tolist()) for i in range(r)]
    matrix = independent.tangent_columns(3, m, m, points)
    actual = independent.rank(matrix, prime)
    expected = 3 * m * m - max(0, h * h - 3 * h)
    assert actual == expected, (h, prime, actual, expected)
    original = json.loads((BASE / "fiber/verify_conic.json").read_text())
    row = next(v for v in original["results"] if v["h"] == h and v["prime"] == prime)
    assert 3 * m * m - actual == row["conic_corank"]
    return {"kind": "conic", "h": h, "prime": prime,
            "rank": actual, "ambient": 3 * m * m, "corank": 3 * m * m - actual}


def allocation_control(k, prime):
    a, b, c, r, pairs = 6, 6, 14, 21, 3
    rng = Random(418 + b + k)
    pure = r - k
    counts = [pure // pairs + (i < pure % pairs) for i in range(pairs)]
    first = []
    for block, count in enumerate(counts):
        for _ in range(count):
            x = [0] * a
            x[2 * block:2 * block + 2] = [rng.randrange(1, prime), rng.randrange(1, prime)]
            first.append(x)
    first.extend([[rng.randrange(1, prime) for _ in range(a)] for _ in range(k)])
    points = [(x, [rng.randrange(1, prime) for _ in range(b)],
               [rng.randrange(1, prime) for _ in range(c)]) for x in first]
    factors_hash = hashlib.sha256(json.dumps(points, separators=(",", ":")).encode()).hexdigest()
    matrix = independent.tangent_columns(a, b, c, points)
    actual = independent.rank(matrix, prime)
    width = a + b + c
    columns = [i * width + j for i in range(r)
               for j in range(width) if i < pure or j < a]
    partial = independent.rank(matrix[:, columns], prime)
    assert actual == a * b * c - (b + 1) * (pairs - k)
    assert partial == a * b * c - (r + (2 * b - 1) * k)
    original = json.loads((BASE / "allocation/VERIFICATION.json").read_text())
    row = next(v for v in original["matrices"] if v["k"] == k and v["prime"] == prime)
    assert row["factors_sha256"] == factors_hash
    assert (row["rank"], row["partial_rank"]) == (actual, partial)
    return {"kind": "one_two_allocation", "k": k, "prime": prime,
            "rank": actual, "partial_rank": partial, "ambient": a * b * c,
            "factors_sha256": factors_hash}


def main():
    checks = []
    for prime in (1009, 1013):
        for h in (4, 6):
            checks.append(conic_control(h, prime))
        for k in (0, 3):
            checks.append(allocation_control(k, prime))
    report = {"status": "PASS", "scope": "eight independent literal-matrix controls",
              "assembly": "explicit scalar column loops, distinct from both primary implementations",
              "elimination": "reversed row order and last nonzero pivot selection",
              "prior_verifier_sha256": EXPECTED_PRIOR_SHA256,
              "rank_dependent_retries": 0, "controls": checks,
              "full_conjecture_proved": False}
    (BASE / "INDEPENDENT_CHECK.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "controls": len(checks), "retries": 0}))


if __name__ == "__main__":
    main()
