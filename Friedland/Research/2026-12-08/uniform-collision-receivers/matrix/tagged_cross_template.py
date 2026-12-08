"""Exact fixed 3 x 6 x 6 tagged-cross template; not a growing-rank test."""

from pathlib import Path
import hashlib
import importlib.util
import json
import numpy as np

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
OLD = REPO / "Friedland/Research/2026-12-08/collision-normalized-jets/verify.py"
spec = importlib.util.spec_from_file_location("collision_exact", OLD)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


def build_tangent(x, y, z):
    a, b, c = len(x), len(y), len(z)
    return np.vstack([
        np.einsum("ij,k,l->ijkl", np.eye(a, dtype=np.int64), y, z).reshape(a, -1),
        np.einsum("i,jk,l->jikl", x, np.eye(b, dtype=np.int64), z).reshape(b, -1),
        np.einsum("i,j,kl->kijl", x, y, np.eye(c, dtype=np.int64)).reshape(c, -1),
    ])


def run(p, seed=20261209):
    rng = np.random.default_rng(seed)
    X = rng.integers(0, p, (7, 3), dtype=np.int64)
    Y = rng.integers(0, p, (12, 6), dtype=np.int64)
    Z = rng.integers(0, p, (12, 6), dtype=np.int64)
    u = rng.integers(0, p, 3, dtype=np.int64)
    T = np.vstack([build_tangent(X[i], Y[i], Z[i]) for i in range(7)]) % p
    A = np.vstack([
        np.einsum("ij,k,l->ijkl", np.eye(3, dtype=np.int64), Y[i], Z[i]).reshape(3, -1)
        for i in range(7, 12)
    ]) % p
    C = np.vstack([T, A])
    J = np.vstack([
        np.einsum("i,j,k->ijk", u, Y[7], Z[8]).reshape(-1),
        np.einsum("i,j,k->ijk", u, Y[8], Z[7]).reshape(-1),
    ]) % p
    K = mod.null(C, p)
    assert mod.rank(T, p) == 91
    assert K.shape == (108, 2)
    small = J @ K % p
    determinant = int((small[0, 0] * small[1, 1] - small[0, 1] * small[1, 0]) % p)
    assert determinant != 0
    assert mod.rank(np.vstack([C, J]), p) == 108
    return {"prime": p, "seed": seed, "format": [3, 6, 6],
            "own_count": 7, "external_count": 5, "tagged_external_labels": [7, 8],
            "pure_rank": 91, "partial_rank": 106, "augmented_rank": 108,
            "reduced_cross_matrix": small.tolist(), "reduced_determinant": determinant,
            "actual_factors": {"X": X.tolist(), "Y": Y.tolist(), "Z": Z.tolist(), "u": u.tolist()}}


def donor_base(p, seed=20261209):
    rng = np.random.default_rng(seed)
    X = rng.integers(0, p, (5, 2), dtype=np.int64)
    X[1] = X[0]
    Y = rng.integers(0, p, (12, 6), dtype=np.int64)
    Z = rng.integers(0, p, (12, 6), dtype=np.int64)
    C = np.vstack(
        [build_tangent(X[i], Y[i], Z[i]) for i in range(5)]
        + [np.einsum("ij,k,l->ijkl", np.eye(2, dtype=np.int64), Y[i], Z[i]).reshape(2, -1)
           for i in range(5, 12)]
    ) % p
    assert mod.rank(C, p) == 72
    return {"prime": p, "seed": seed, "format": [2, 6, 6],
            "own_count": 5, "external_count": 7, "collision_pair": [0, 1],
            "augmented_rank": 72,
            "actual_factors": {"X": X.tolist(), "Y": Y.tolist(), "Z": Z.tolist()}}


def anchor_cross(p, seed=20261210):
    rng = np.random.default_rng(seed)
    X = rng.integers(0, p, (7, 3), dtype=np.int64)
    Y = rng.integers(0, p, (7, 6), dtype=np.int64)
    W = rng.integers(0, p, (7, 3), dtype=np.int64)
    Z = rng.integers(0, p, (7, 6), dtype=np.int64)
    U = rng.integers(0, p, (8, 6), dtype=np.int64)
    V = rng.integers(0, p, (8, 6), dtype=np.int64)
    rows = []
    for i in range(7):
        rows.extend(np.einsum("i,j,kl->kijl", X[i], Y[i], np.eye(6, dtype=np.int64)).reshape(6, -1))
        rows.extend(np.einsum("i,jk,l->jikl", W[i], np.eye(6, dtype=np.int64), Z[i]).reshape(6, -1))
    C = np.asarray(rows) % p
    ranks = [mod.rank(C, p)]
    assert ranks[0] == 84
    for i in range(8):
        A = np.einsum("ij,k,l->ijkl", np.eye(3, dtype=np.int64), U[i], V[i]).reshape(3, -1)
        C = np.vstack([C, A]) % p
        ranks.append(mod.rank(C, p))
        assert ranks[-1] == 84 + 3*(i+1)
    return {"prime": p, "seed": seed, "format": [3, 6, 6],
            "cross_own_counts": [7, 7], "external_count": 8,
            "prefix_ranks": ranks,
            "actual_factors": {"X": X.tolist(), "Y": Y.tolist(), "W": W.tolist(),
                               "Z": Z.tolist(), "U": U.tolist(), "V": V.tolist()}}


if __name__ == "__main__":
    out = {"status": "PASS", "purpose": "fixed tagged-cross tile used in a symbolic all-width construction",
           "old_verifier_sha256": hashlib.sha256(OLD.read_bytes()).hexdigest(),
           "checks": [run(p) for p in [1009, 1013]],
           "donor_base_checks": [donor_base(p) for p in [1009, 1013]],
           "anchor_cross_checks": [anchor_cross(p) for p in [1009, 1013]]}
    (HERE / "TAGGED_CROSS_TEMPLATE_CHECKS.json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({"status": out["status"], "ranks": [[c["prime"], c["partial_rank"], c["augmented_rank"], c["reduced_determinant"]] for c in out["checks"]]}))
