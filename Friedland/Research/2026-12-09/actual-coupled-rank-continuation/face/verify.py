"""Small exact checks of stationary isolation and intrinsic new-group relations."""
from pathlib import Path
from random import Random
import hashlib
import importlib.util
import json

import numpy as np

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[2]
PRIOR = RESEARCH / "2026-12-08/full-proof-audit-and-two-arm-reconciliation/independent_check.py"
OLD_REPORT = RESEARCH / "2026-12-08/shared-factor-first-order-completion/face/VERIFICATION.json"
assert hashlib.sha256(PRIOR.read_bytes()).hexdigest() == "6a5f0c90e52c05a16c0af100698ca3b76b7ce06dd91958bea504de969820f3c5"
assert hashlib.sha256(OLD_REPORT.read_bytes()).hexdigest() == "3b1d85efaab29d003716e2b0f939bfe6a6151d5206f84a9d6c94b6163faa6c57"
spec = importlib.util.spec_from_file_location("prior_literal", PRIOR)
prior = importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)
SAVED = json.loads(OLD_REPORT.read_text())["checks"]
PRIMES = (1009, 1013)


def tangent(a, b, c, points):
    return prior.tangent_columns(a, b, c, points)


def second_arms(a, b, c, pairs):
    out = []
    for x, z in pairs:
        for j in range(b):
            col = np.zeros((a, b, c), dtype=np.int64)
            col[:, j, :] = np.outer(x, z)
            out.append(col.ravel())
    return np.array(out, dtype=np.int64).T


def pair_corank(a, c, t, e):
    if t == 0:
        return 2 * max(a * c - e, 0)
    if t == 1:
        return max((a - 1) * (c - 1) - e, 0) + max(a * c - 1 - e, 0)
    if t <= a:
        return max(2 * a * c - t * (a + c) - 2 * e, 0)
    if t >= min(c, 2 * a):
        return 0
    n, q = 2 * a - t, c - t
    return max(n * q - (e if n == 1 else 2 * e), 0)


def stationary_controls():
    records = []
    for a, b, c, r, h, k in [(6, 8, 6, 16, 2, 2), (4, 4, 4, 7, 2, 1), (5, 6, 5, 11, 2, 2)]:
        rng = Random(260812 + 10000 * a + 100 * b + c)
        vec = lambda n: [rng.randrange(1, 98) for _ in range(n)]
        old = [(vec(a), vec(b), vec(c)) for _ in range(r)]
        new = [(vec(a), vec(h), vec(c)) for _ in range(k)]
        velocities = [vec(h) for _ in range(r)]
        full_old = tangent(a, b, c, old)
        radial_new = second_arms(a, b, c, [(x, z) for x, y, z in new])
        products = np.array([np.outer(x, z).ravel() for x, y, z in old + new], dtype=np.int64).T
        factors_hash = hashlib.sha256(json.dumps({"old": old, "new": new, "velocities": velocities}, separators=(",", ":")).encode()).hexdigest()
        for prime in PRIMES:
            old_record = next(q for q in SAVED if q["shape"] == [a, b, c] and q["prime"] == prime)
            assert factors_hash == old_record["integer_factors_sha256"]
            assert prior.rank(products, prime) == r + k
            for moved in (0, 1, 2):
                keep = []
                width = a + b + c
                for i in range(r):
                    keep.extend(range(i * width, (i + 1) * width) if i >= moved else range(i * width + a, i * width + a + b))
                stationary = np.concatenate([full_old[:, keep], radial_new], axis=1)
                stationary_rank = prior.rank(stationary, prime)
                promoted = new + [(x, velocities[i], z) for i, (x, y, z) in enumerate(old[:moved])]
                local = np.concatenate([
                    tangent(a, h, c, promoted),
                    second_arms(a, h, c, [(x, z) for x, y, z in old[moved:]])
                ], axis=1)
                local_corank = a * h * c - prior.rank(local, prime)
                expected = pair_corank(min(a, c), max(a, c), k + moved, r - moved)
                assert local_corank == expected
                saved_full = next(q["full"] for q in old_record["rows"] if q["moved"] == moved)
                actual_corank = a * (b + h) * c - saved_full
                isolated = stationary_rank == a * b * c
                if isolated:
                    assert actual_corank == local_corank
                records.append({
                    "old_shape": [a, b, c], "old_points": r, "h": h, "new_points": k,
                    "prime": prime, "moved": moved,
                    "stationary_rank": stationary_rank, "old_ambient": a * b * c,
                    "stationary_is_full": isolated,
                    "local_promoted_corank": local_corank,
                    "retained_original_corank": actual_corank,
                    "factors_sha256": factors_hash,
                })
    return records


def new_group_controls():
    records = []
    cases = [(3, 4, 5, 1, 2), (4, 3, 6, 1, 3), (4, 3, 6, 2, 3), (3, 4, 5, 2, 4), (3, 4, 5, 2, 5)]
    for a, b, c, h, k in cases:
        rng = Random(260913 + a * 10000 + c * 100 + h * 10 + k)
        vec = lambda n: [rng.randrange(1, 98) for _ in range(n)]
        new = [(vec(a), [0] * b + vec(h), vec(c)) for _ in range(k)]
        matrix = tangent(a, b + h, c, new)
        local_rank = k * (a + c - k) if h == 1 else 2 * a * c - pair_corank(a, c, k, 0)
        expected = b * k + local_rank
        redundancy = k * (a + b + c + h - 2) - expected
        digest = hashlib.sha256(json.dumps(new, separators=(",", ":")).encode()).hexdigest()
        for prime in PRIMES:
            actual = prior.rank(matrix, prime)
            assert actual == expected
            records.append({"a": a, "b": b, "c": c, "h": h, "k": k, "prime": prime, "rank": actual, "new_group_redundancy": redundancy, "factors_sha256": digest})
    return records


if __name__ == "__main__":
    stationary = stationary_controls()
    new_groups = new_group_controls()
    arithmetic = []
    for a in (6, 7, 8, 12, 30):
        k = a * a // (3 * a - 2)
        r = a * a - k
        old_num, old_den = 3 * a * a * (2 * a - 2), 6 * a - 4
        assert r == (old_num + old_den - 1) // old_den
        assert 2 <= k < a and 3 * a <= 2 * (a - 1) ** 2
        assert a * a * (6 * a - 3) == 3 * a * a * (2 * a - 1)
        arithmetic.append({"a": a, "old_expected_points": r, "new_points": k, "target_points": a * a, "forced_corank_at_least": k * (k - 1)})
    result = {
        "status": "PASS", "primes": list(PRIMES), "rank_dependent_retries": 0,
        "same_integer_factors_at_both_primes": True,
        "stationary_controls": stationary, "new_group_controls": new_groups,
        "arithmetic_controls": arithmetic,
        "new_exact_rank_computations": 52,
        "retained_original_jacobians_reused_not_rerun": 18,
        "scope": "finite transcription controls; all-dimensional statements rely on the symbolic proof",
        "universal_completion_proved": False, "full_conjecture_proved": False,
    }
    (HERE / "VERIFICATION.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "new_rank_computations": result["new_exact_rank_computations"], "stationary": [{"shape": x["old_shape"], "prime": x["prime"], "moved": x["moved"], "rank": x["stationary_rank"], "full": x["stationary_is_full"], "local_corank": x["local_promoted_corank"], "original_corank": x["retained_original_corank"]} for x in stationary]}))
