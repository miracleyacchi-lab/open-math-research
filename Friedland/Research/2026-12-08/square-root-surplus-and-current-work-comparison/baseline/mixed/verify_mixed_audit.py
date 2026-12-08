"""Exact checks of chart index ordering and actual mixed relative pencils.

All ranks are over GF(p). The proof in ACTUAL_MIXED_RELATIVE_POSITION.md
is independent of finite testing. This script does not treat entries of
different groups as independent generic matrices.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
from math import ceil
import numpy as np

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "projective_pencil_source", ROOT / "sources/PROJECTIVE_PENCIL_VERIFY.py")
chart = importlib.util.module_from_spec(spec)
spec.loader.exec_module(chart)
rank, ker = chart.rank, chart.ker


def coefficient_matrix(P0, P1, degree):
    """All coefficients of (P0 + T P1) sum_{i=0}^degree T^i v_i."""
    rows, cols = P0.shape
    out = np.zeros(((degree + 2) * rows, (degree + 1) * cols),
                   dtype=np.int64)
    for j in range(degree + 1):
        out[j * rows:(j + 1) * rows, j * cols:(j + 1) * cols] = P0
        out[(j + 1) * rows:(j + 2) * rows, j * cols:(j + 1) * cols] = P1
    return out


def targeted_chart_checks():
    out = []
    for prime in (1009, 1013):
        for d, w, k in [(14, 4, 2), (9, 3, 3)]:
            X, V, L, F, K, _ = chart.line_chart(d, w, ceil((d - 1) / w))
            if k < L.shape[1]:
                L = L[:, :k]
            else:
                L = np.pad(L, ((0, 0), (0, k - L.shape[1])))
            got, _ = chart.check(X, V, L, F, K, prime)
            want = min(k * w, d - 1)
            assert got == want
            out.append(dict(prime=prime, d=d, q=1, p=d-1, w=w,
                            k=k, rank=got, expected=want))
        for q, p, k in [(7, 1, 4), (2, 5, 5), (3, 2, 3),
                        (4, 5, 2), (4, 5, 7)]:
            X, V, L, F, K = chart.general_pencil(q, p, k, prime)
            got, _ = chart.check(X, V, L, F, K, prime)
            want = min(2 * k, q * p, q + 2 * p - 2)
            assert got == want
            out.append(dict(prime=prime, d=q+p, q=q, p=p, w=2,
                            k=k, rank=got, expected=want))
    return out


def abstract_pencil_controls():
    """Positive/negative controls, independently evaluated at D+1 nodes.

    Every D-minor has degree at most D; hence evaluations at D+1 distinct
    field elements decide whether any such minor is a nonzero polynomial.
    These controls validate indexing, not any geometric genericity claim.
    """
    prime = 1009
    out = []
    for D in (1, 2, 3, 5):
        P0 = np.vstack([np.eye(D, dtype=np.int64),
                        np.zeros((1, D), dtype=np.int64)])
        P1 = np.zeros_like(P0)
        for j in range(D):
            P1[j + 1, j] = 1
        families = [("full_column_chain", P0, P1)]

        # A right singular chain whose shortest polynomial kernel has
        # degree D-1. Zero rows make target dimension at least D.
        S0 = np.zeros((D + 1, D), dtype=np.int64)
        S1 = np.zeros_like(S0)
        for j in range(D - 1):
            S0[j, j] = 1
            S1[j, j + 1] = -1
        families.append(("right_singular_chain", S0, S1))
        for name, A, B in families:
            generic_rank = max(rank(A + z * B, prime)
                               for z in range(D + 1))
            T = coefficient_matrix(A, B, D - 1)
            tr = rank(T, prime)
            assert (generic_rank == D) == (tr == D * D)
            if name == "right_singular_chain":
                assert generic_rank == D - 1
                assert T.shape[1] - tr == 1
                if D > 1:
                    short = coefficient_matrix(A, B, D - 2)
                    assert rank(short, prime) == short.shape[1]
                witness = np.zeros((D, D), dtype=np.int64)
                # v(T)=(T^(D-1), T^(D-2), ..., 1).
                for j in range(D):
                    witness[D - 1 - j, j] = 1
                assert not np.any(T @ witness.ravel() % prime)
            out.append(dict(prime=prime, name=name, domain_dimension=D,
                            generic_pencil_rank=generic_rank,
                            coefficient_rows=T.shape[0],
                            coefficient_columns=T.shape[1],
                            coefficient_rank=tr))
    return out


def literal_local_conormal(d, Y, Z, own_labels, own_X, prime):
    r, m = Y.shape
    radial = (Y[:, :, None] * Z[:, None, :]).reshape(r, m*m) % prime
    equations = [np.kron(np.eye(d, dtype=np.int64), radial)]
    E = np.eye(m, dtype=np.int64)
    for label, x in zip(own_labels, own_X):
        equations.append(np.einsum("a,ub,c->uabc", x, E, Z[label])
                         .reshape(m, d*m*m) % prime)
        equations.append(np.einsum("a,b,uc->uabc", x, Y[label], E)
                         .reshape(m, d*m*m) % prime)
    equations = np.vstack(equations) % prime
    W = ker(equations, prime)
    assert not np.any(equations @ W.T % prime)
    return W.reshape(len(W), d, m, m), len(equations)


def literal_evaluation(W, x, y, z, prime):
    left = np.einsum("habc,a,c->bh", W, x, z, optimize=True) % prime
    right = np.einsum("habc,a,b->ch", W, x, y, optimize=True) % prime
    assert not np.any(y @ left % prime)
    assert not np.any(z @ right % prime)
    return np.vstack([left, right]) % prime


def actual_dependent_column_fixture():
    prime, seed = 1009, 20261208
    rng = np.random.default_rng(seed)
    a, m, r = 9, 14, 51
    Y = rng.integers(1, prime, (r, m), dtype=np.int64)
    Z = rng.integers(1, prime, (r, m), dtype=np.int64)
    mixed = r - 1
    allocations = [(4, 22, 8), (3, 17, 0), (2, 11, 4)]
    current = 0
    groups = {}
    fixture = dict(prime=prime, seed=seed, a=a, b=m, c=m, r=r,
                   Y=Y.tolist(), Z=Z.tolist(), mixed_label=mixed, groups=[])
    for d, count, expected in allocations:
        labels = list(range(current, current + count))
        current += count
        X = rng.integers(1, prime, (count, d), dtype=np.int64)
        W, eqrows = literal_local_conormal(d, Y, Z, labels, X, prime)
        assert len(W) == expected, (d, len(W), expected)
        x = rng.integers(1, prime, d, dtype=np.int64)
        M = literal_evaluation(W, x, Y[mixed], Z[mixed], prime)
        assert rank(M, prime) == expected
        groups[d] = (W, M)
        rec = dict(d=d, own_count=count, own_labels=labels, own_X=X.tolist(),
                   mixed_x=x.tolist(), local_conormal_dimension=len(W),
                   constraint_rows=eqrows,
                   own_Y_rank=rank(Y[labels], prime),
                   own_Z_rank=rank(Z[labels], prime))
        fixture["groups"].append(rec)
        print(f"literal local d={d}, marks={count}, conormal={len(W)}",
              flush=True)
    assert current == mixed
    joint = np.hstack([groups[d][1] for d, _, _ in allocations])
    total = sum(expected for _, _, expected in allocations)
    jr = rank(joint, prime)
    assert jr == total == 12

    W2 = groups[2][0]
    D = len(W2)
    E2 = np.eye(2, dtype=np.int64)
    M0 = literal_evaluation(W2, E2[0], Y[mixed], Z[mixed], prime)
    M1 = literal_evaluation(W2, E2[1], Y[mixed], Z[mixed], prime)
    R = np.hstack([groups[4][1], groups[3][1]])
    assert rank(R, prime) == R.shape[1] == 8
    ambient = R.shape[0]
    T = coefficient_matrix(M0, M1, D - 1)
    copies = np.kron(np.eye(D + 1, dtype=np.int64), -R)
    enlarged = np.hstack([T, copies]) % prime
    er = rank(enlarged, prime)
    assert er == enlarged.shape[1] == 56

    # Independent direct evaluations at D+1 finite parameters. At least one
    # is full rank if any full pencil minor is nonzero.
    direct = [rank(np.hstack([R, M0 + z * M1]), prime)
              for z in range(D + 1)]
    assert max(direct) == R.shape[1] + D == total
    fixture["checks"] = dict(
        local_dimensions=[len(groups[d][0]) for d, _, _ in allocations],
        joint_evaluation_rows=joint.shape[0],
        intrinsic_target_dimension=2*m-2,
        joint_evaluation_rank=jr,
        repeated_coefficient_rows=enlarged.shape[0],
        repeated_coefficient_columns=enlarged.shape[1],
        repeated_coefficient_rank=er,
        pencil_direct_node_ranks=direct,
        original_tangent_rank_by_literal_conormal_decomposition=a*m*m,
        claims_new_coverage=False,
    )
    fpath = ROOT / "ACTUAL_MIXED_FIXTURE.json"
    raw = (json.dumps(fixture, indent=2) + "\n").encode()
    fpath.write_bytes(raw)
    return dict(prime=prime, seed=seed, fixture=fpath.name,
                fixture_sha256=hashlib.sha256(raw).hexdigest(),
                **fixture["checks"])


if __name__ == "__main__":
    results = dict(date="2026-12-08 JST",
                   scope="Exact finite controls; no extrapolation to arbitrary widths",
                   chart_checks=targeted_chart_checks(),
                   pencil_controls=abstract_pencil_controls(),
                   actual_dependent_columns=actual_dependent_column_fixture())
    results["counts"] = dict(targeted_chart_checks=len(results["chart_checks"]),
                             abstract_pencil_controls=len(results["pencil_controls"]),
                             actual_dependent_column_configurations=1)
    results["status"] = "PASS"
    (ROOT / "MIXED_AUDIT_CHECKS.json").write_text(
        json.dumps(results, indent=2) + "\n")
    print(json.dumps(results["counts"], sort_keys=True), flush=True)
    print("PASS", flush=True)
