"""Focused actual raw controls for the full projected-normal band.

The same seeded integer U_j and v_(alpha,j) define a rational configuration
and its reductions at both primes.  No search or resampling is performed.
Raw derivatives come from the literal normalized annihilator equations;
the predicted rows are constructed separately from ell, U, and v only.
These finite controls are regression evidence, not the universal proof.
"""
from itertools import product
from pathlib import Path
from random import Random
import argparse
import hashlib
import json
import platform
import time
import traceback

import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sources.verify import inverse, rank


BASE_SEED = 20261208
COEFFICIENT_BOUND = 9
PRIMES = (1000003, 1000033)
CASES = (
    (2, 2, 2, 1), (2, 2, 2, 3),
    (3, 5, 3, 4), (3, 5, 3, 5), (3, 5, 3, 6),
    (3, 5, 4, 6), (3, 5, 4, 7),
    (4, 11, 4, 10), (4, 11, 4, 11), (4, 11, 4, 12),
    (5, 17, 5, 17), (5, 18, 5, 18), (5, 19, 5, 19),
    (6, 28, 3, 14), (6, 29, 3, 14), (6, 29, 3, 15),
    (4, 12, 4, 20), (4, 10, 4, 1),
)
RATIONAL_CASES = ((3, 5, 3, 5), (3, 5, 4, 7), (4, 11, 4, 11))


def digest(obj):
    encoded = json.dumps(obj, separators=(",", ":"), sort_keys=True).encode()
    return hashlib.sha256(encoded).hexdigest()


def case_name(shape):
    w, q, p, k = shape
    return f"w{w}_q{q}_p{p}_k{k}"


def configuration(shape):
    w, q, p, k = shape
    assert 2 <= w <= q <= w * (w - 1) and min(p, k) >= 1
    u = w - 1
    seed_text = f"full-normal-band-v1:{BASE_SEED}:{w}:{q}:{p}:{k}"
    seed = int.from_bytes(hashlib.sha256(seed_text.encode()).digest()[:8], "big")
    rng = Random(seed)
    U = [[[rng.randint(-COEFFICIENT_BOUND, COEFFICIENT_BOUND)
           for _ in range(k)] for _ in range(u)] for _ in range(p)]
    coefficients = [[[rng.randint(-COEFFICIENT_BOUND, COEFFICIENT_BOUND)
                      for _ in range(u)] for _ in range(p)] for _ in range(q)]
    nodes, ell, rejected_nodes = [], [], []
    candidate = 1
    while len(nodes) < q:
        row = [candidate ** i for i in range(w)]
        if all(all(z % prime != 0 for z in row) and sum(row) % prime != 0
               for prime in PRIMES):
            nodes.append(candidate)
            ell.append(row)
        else:
            rejected_nodes.append(candidate)
        candidate += 1
    # These are one rational construction, not separately sampled field data.
    return {
        "shape_w_q_p_k": list(shape), "u": u, "attempt": 0,
        "base_seed": BASE_SEED, "seed_derivation": seed_text,
        "coefficient_seed_integer": str(seed),
        "rng": "Python random.Random (MT19937), nested U[j][i][slot] then v[alpha][j][i]",
        "coefficient_interval_inclusive": [-COEFFICIENT_BOUND, COEFFICIENT_BOUND],
        "U": U, "v_coefficients": coefficients,
        "vandermonde_nodes": nodes, "ell_integer": ell,
        "rejected_nodes_for_common_denominators": rejected_nodes,
        "denominator_primes_checked_together": list(PRIMES),
        "root_lift_rule": "a[j][i]=U[j][i] for i<u; a[j][u]=-sum_i U[j][i]",
        "normal_rule": "n0=(v_coefficients[alpha][j],0); n=n0-(ell.n0/ell.ones)*ones; m=ell*n",
    }


def actual_parameters(cfg, prime=None):
    w, q, p, k = cfg["shape_w_q_p_k"]
    d, u = p + q, w - 1

    def red(z):
        return int(z) % prime if prime is not None else sp.Rational(z)

    def div(a, b):
        return (int(a) * pow(int(b) % prime, -1, prime) % prime
                if prime is not None else sp.Rational(a, b))

    ell = [[red(z) for z in row] for row in cfg["ell_integer"]]
    assert all(all(row) and red(sum(row)) for row in ell)
    root_lifts = [
        [list(row) for row in block]
        + [[-sum(block[i][slot] for i in range(u)) for slot in range(k)]]
        for block in cfg["U"]
    ]
    assert all(sum(root_lifts[j][i][slot] for i in range(w)) == 0
               for j, slot in product(range(p), range(k)))
    m = [[[0] * w for _ in range(p)] for _ in range(q)]
    for a, j in product(range(q), range(p)):
        n0 = list(cfg["v_coefficients"][a][j]) + [0]
        offset = div(sum(ell[a][i] * n0[i] for i in range(w)), sum(ell[a]))
        n = [red(z - offset) for z in n0]
        m[a][j] = [red(ell[a][i] * n[i]) for i in range(w)]
        assert red(sum(m[a][j])) == 0
        assert all(div(m[a][j][i], ell[a][i]) == n[i] for i in range(w))
    normals = [[[0] * w for _ in range(d)] for _ in range(q)]
    for a in range(q):
        normals[a][a] = list(ell[a])
        for j in range(p):
            normals[a][q + j] = [red(-z) for z in m[a][j]]
    x, second, lifts = [], [], []
    for a, i in product(range(q), range(1, w)):
        first = [0] * d
        first[a] = 1
        projected = [0] * w
        projected[i] = 1
        projected[0] = red(-div(ell[a][i], ell[a][0]))
        x.append(first)
        second.append(projected)
        lifts.append([0] * k)
    for j, i in product(range(p), range(w)):
        first = [0] * d
        first[q + j] = 1
        for a in range(q):
            first[a] = div(m[a][j][i], ell[a][i])
        projected = [0] * w
        projected[i] = 1
        x.append(first)
        second.append(projected)
        lifts.append([red(z) for z in root_lifts[j][i]])

    # Independent target construction: no use of m, n, actual factors, or solve.
    predicted = [[0] * (w * k) for _ in range(q * p)]
    for a, j, s, slot in product(range(q), range(p), range(w), range(k)):
        image = sum(cfg["v_coefficients"][a][j][i] * cfg["U"][j][i][slot]
                    for i in range(u))
        predicted[a * p + j][s * k + slot] = red(cfg["ell_integer"][a][s] * image)
    return x, second, lifts, normals, predicted


def finite_control(cfg, prime):
    w, q, p, k = cfg["shape_w_q_p_k"]
    d, t = q + p, (q + p) * w - q
    # Bound every unreduced dot product used below away from int64 overflow.
    assert d * w * (prime - 1) ** 2 < 2 ** 63
    x, second, lifts, normals, predicted = [
        np.array(value, dtype=np.int64) % prime
        for value in actual_parameters(cfg, prime)
    ]
    products = (x[:, :, None] * second[:, None, :]).reshape(t, d * w) % prime
    product_rank = rank(products, prime)
    assert product_rank == t
    assert not np.any(products @ normals.reshape(q, -1).T % prime)
    evaluations = normals.sum(axis=2) % prime
    expected_eval = np.zeros((q, d), dtype=np.int64)
    for a, ell in enumerate(cfg["ell_integer"]):
        expected_eval[a, a] = sum(ell) % prime
    assert np.array_equal(evaluations, expected_eval)
    assert rank(evaluations, prime) == q
    normalization = np.zeros((q, d * w), dtype=np.int64)
    for a in range(q):
        normalization[a, a * w:(a + 1) * w] = 1
    square = np.vstack((products, normalization))
    square_inverse = inverse(square, prime)
    assert np.array_equal(square @ square_inverse % prime, np.eye(d * w, dtype=np.int64))

    # Recover the kernel basis itself from the raw normalized system.
    base_rhs = np.vstack((np.zeros((t, q), dtype=np.int64), expected_eval[:, :q].T))
    recovered = (square_inverse @ base_rhs % prime).T.reshape(q, d, w)
    assert np.array_equal(recovered, normals)

    # Y_epsilon=graph(epsilon*S) gives second_h-epsilon*S(lift_h),
    # so differentiation has the positive right-hand side F(x_h,S lift_h).
    contractions = np.einsum("adw,td->taw", recovered, x) % prime
    rhs = (contractions[:, :, :, None] * lifts[:, None, None, :]).reshape(t, q * w * k) % prime
    full_rhs = np.vstack((rhs, np.zeros((q, q * w * k), dtype=np.int64)))
    derivative = square_inverse @ full_rhs % prime
    assert np.array_equal(square @ derivative % prime, full_rhs)
    derivative = derivative.reshape(d, w, q, w, k)
    raw = derivative[q:].sum(axis=1).transpose(1, 0, 2, 3).reshape(q * p, w * k) % prime
    equal = np.array_equal(raw, predicted)
    observed = rank(raw, prime)
    expected = min(p * q, w * k)
    raw_list, predicted_list = raw.tolist(), predicted.tolist()
    return {
        "field": f"F_{prime}", "prime": prime,
        "literal_product_rank": product_rank, "expected_product_rank": t,
        "normal_evaluation_rank": q, "normalization_size": d * w,
        "normalization_inverse_exists": True, "normalization_inverse_identity_checked": True,
        "normalized_kernel_recovered_entrywise": True,
        "raw_derivative_system_residual_zero": True,
        "raw_equals_predicted_entrywise": bool(equal),
        "entry_comparisons": q * p * w * k,
        "mismatch_count": int(np.count_nonzero(raw != predicted)),
        "differential_rank": observed, "expected_differential_rank": expected,
        "root_U_ranks": [rank(block, prime) for block in cfg["U"]],
        "source_dimension": w * k, "target_dimension": p * q,
        "raw_matrix_shape": [q * p, w * k],
        "raw_derivative_sha256": digest(raw_list),
        "predicted_derivative_sha256": digest(predicted_list),
        "status": "ENTRY_MISMATCH" if not equal else "PASS" if observed == expected else "RANK_DROP",
    }


def rational_control(cfg):
    w, q, p, k = cfg["shape_w_q_p_k"]
    d, t = q + p, (q + p) * w - q
    x, second, lifts, normals, predicted = actual_parameters(cfg)
    products = sp.Matrix([[x[h][a] * second[h][i] for a, i in product(range(d), range(w))]
                          for h in range(t)])
    normal_matrix = sp.Matrix([[normals[a][b][i] for b, i in product(range(d), range(w))]
                               for a in range(q)])
    assert products * normal_matrix.T == sp.zeros(t, q)
    normalization = sp.zeros(q, d * w)
    for a, i in product(range(q), range(w)):
        normalization[a, a * w + i] = 1
    square = products.col_join(normalization)
    square_inverse = square.inv(method="DM")
    assert square * square_inverse == sp.eye(d * w)
    base_rhs = sp.zeros(d * w, q)
    for a in range(q):
        base_rhs[t + a, a] = sum(cfg["ell_integer"][a])
    recovered = (square_inverse * base_rhs).T
    assert recovered == normal_matrix
    assert recovered * normalization.T == sp.diag(*[sum(row) for row in cfg["ell_integer"]])

    rhs = sp.zeros(d * w, q * w * k)
    for h, a, s in product(range(t), range(q), range(w)):
        contraction = sum(recovered[a, b * w + s] * x[h][b] for b in range(d))
        if contraction:
            for slot in range(k):
                rhs[h, (a * w + s) * k + slot] = contraction * lifts[h][slot]
    derivative = square_inverse * rhs
    assert square * derivative == rhs
    raw = sp.zeros(q * p, w * k)
    for a, j, s, slot in product(range(q), range(p), range(w), range(k)):
        raw[a * p + j, s * k + slot] = sum(
            derivative[(q + j) * w + i, (a * w + s) * k + slot] for i in range(w))
    predicted_matrix = sp.Matrix(predicted)
    equal = raw == predicted_matrix
    observed = len(DomainMatrix.from_Matrix(raw).rref_den()[2])
    product_rank = len(DomainMatrix.from_Matrix(products).rref_den()[2])
    assert product_rank == t
    expected = min(p * q, w * k)
    encode = lambda matrix: [[str(z) for z in row] for row in matrix.tolist()]
    raw_list, predicted_list = encode(raw), encode(predicted_matrix)
    return {
        "field": "Q", "prime": None,
        "literal_product_rank": product_rank, "expected_product_rank": t,
        "normal_evaluation_rank": q, "normalization_size": d * w,
        "normalization_inverse_exists": True, "normalization_inverse_identity_checked": True,
        "normalized_kernel_recovered_entrywise": True,
        "raw_derivative_system_residual_zero": True,
        "raw_equals_predicted_entrywise": bool(equal),
        "entry_comparisons": q * p * w * k,
        "mismatch_count": sum(a != b for a, b in zip(raw, predicted_matrix)),
        "differential_rank": observed, "expected_differential_rank": expected,
        "source_dimension": w * k, "target_dimension": p * q,
        "raw_matrix_shape": [q * p, w * k],
        "raw_derivative_sha256": digest(raw_list),
        "predicted_derivative_sha256": digest(predicted_list),
        "rank_method": "exact DomainMatrix.rref_den; no modular rank substituted for Q rank",
        "status": "ENTRY_MISMATCH" if not equal else "PASS" if observed == expected else "RANK_DROP",
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("results"))
    parser.add_argument("--only", choices=("all", "finite", "rational"), default="all")
    args = parser.parse_args(argv)
    args.output.mkdir(parents=True, exist_ok=True)
    configurations = {shape: configuration(shape) for shape in CASES}
    records = []
    jobs = []
    if args.only in ("all", "finite"):
        jobs.extend((shape, prime) for shape in CASES for prime in PRIMES)
    if args.only in ("all", "rational"):
        jobs.extend((shape, None) for shape in RATIONAL_CASES)
    for shape, prime in jobs:
        cfg = configurations[shape]
        started = time.perf_counter()
        label = case_name(shape) + (f"_mod_{prime}" if prime else "_Q")
        try:
            result = finite_control(cfg, prime) if prime else rational_control(cfg)
        except Exception as error:
            result = {"field": f"F_{prime}" if prime else "Q", "prime": prime,
                      "status": "ERROR", "exception_type": type(error).__name__,
                      "exception_message": str(error), "traceback": traceback.format_exc()}
        result["elapsed_seconds"] = round(time.perf_counter() - started, 6)
        result["configuration"] = cfg
        result["configuration_sha256"] = digest(cfg)
        path = args.output / (label + ".json")
        path.write_text(json.dumps(result, indent=2) + "\n")
        summary = {key: value for key, value in result.items()
                   if key not in ("configuration", "raw_derivative", "traceback")}
        summary["shape_w_q_p_k"] = list(shape)
        summary["result_file"] = path.name
        records.append(summary)
        print(f"{label}: {result['status']} rank {result.get('differential_rank', '?')}/"
              f"{result.get('expected_differential_rank', '?')} ({result['elapsed_seconds']} s)", flush=True)
    summary = {
        "status": "PASS" if all(r["status"] == "PASS" for r in records) else "OBSERVED_FAILURES",
        "base_seed": BASE_SEED, "primes": list(PRIMES),
        "finite_shapes": len(CASES),
        "finite_field_systems": sum(r["prime"] is not None for r in records),
        "rational_systems": sum(r["prime"] is None for r in records),
        "passed_systems": sum(r["status"] == "PASS" for r in records),
        "failed_or_rank_drop_systems": sum(r["status"] != "PASS" for r in records),
        "total_entry_comparisons": sum(r.get("entry_comparisons", 0) for r in records),
        "resampling_attempts": 0,
        "software": {"python": platform.python_version(), "numpy": np.__version__, "sympy": sp.__version__},
        "scope": "Focused literal raw differential regression controls; the all-parameter theorem is a separate paper proof. No proof of the full Friedland conjecture or Lean verification is asserted.",
        "controls": records,
    }
    (args.output / "verification.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"{summary['status']}: {summary['passed_systems']}/{len(records)} controls; "
          f"{summary['total_entry_comparisons']} entry comparisons", flush=True)
    return 0 if summary["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
