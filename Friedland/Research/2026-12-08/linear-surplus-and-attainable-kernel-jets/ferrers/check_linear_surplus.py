"""Finite controls for LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md.

The proof establishes all dimensions. These checks independently recompute
the actual scalar response from the frozen remainder functional, exhaust
small finite-field rank-one loci, check the uniform inequalities over a
stated finite range, and rank literal uneliminated mixed-head equations at
three new actual tuples. No old output or frozen source is modified.
"""
from pathlib import Path
import hashlib
import importlib.util
import itertools
import json
import sys
import numpy as np

sys.dont_write_bytecode = True  # Frozen imported sources must remain untouched.

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PRIME = 1000003
FROZEN = {
    "round3/geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md":
        "349774b13813980149ed276519bf1f03bdb2f5e625d968ba4baea775b562efd8",
    "next_round/geometry/HIGHER_OVERFLOW_FORMULA.md":
        "9998dc413006487d662975a2415601de8f89fab796890e90b27b28eacb03c5c6",
    "next_round/root/OPENNESS_TRANSFER.md":
        "3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24",
    "next_round/geometry/verify_higher_overflow.py":
        "2aa035c7daf6dd0a67f68ac6e69a679e29cc2a440606a59e04ca42c2b98412b6",
    "next_round/root/verify_full_gamma_literal.py":
        "c049de75bbe68cf4cb46099ba028a44b9ace2b66e758a50df6b2e938886b0bcf",
}


def source_path(relative):
    bundled = HERE / "sources" / Path(relative).name
    return bundled if bundled.is_file() else ROOT / relative


def load_frozen(relative, name):
    spec = importlib.util.spec_from_file_location(name, source_path(relative))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def response_tensor(rho):
    """Coefficients of the exact polynomial R, before invertible T^-3."""
    s, a = rho + 1, 2 * rho + 3
    out = np.zeros((a, rho, rho), dtype=np.int64)
    for b in range(rho):
        for z in range(rho):
            total = b + z
            N = s + 2 + total
            coeff = (3 + z + b % 2) // 2 - 1
            if total <= rho - 2:
                out[N, b, z] = coeff
            elif total == rho - 1:
                out[N, b, z] = coeff - s % 2
                out[0, b, z] = -1
            else:
                coeff = s // 2 - b // 2
                out[total - rho, b, z] = coeff
                out[total - rho + 1, b, z] = -coeff
    return out


def check_actual_responses():
    module = load_frozen("next_round/geometry/verify_higher_overflow.py",
                         "frozen_actual_overflow")
    records = []
    for rho in range(3, 13):
        s, a = rho + 1, 2 * rho + 3
        moments = module.actual_moments(s)
        proposed = response_tensor(rho)
        for b in range(rho):
            for z in range(rho):
                actual = module.actual_product(s + 1 + b, 3 + z, moments, a)
                expected = {d: int(proposed[d, b, z]) for d in range(a)
                            if proposed[d, b, z]}
                assert actual == expected, (rho, b, z, actual, expected)
        records.append({"rho": rho, "a": a, "monomial_pairs": rho * rho})
    return {"method": "independent remainder recurrence modulo Q_a(X)/(X-t)",
            "records": records, "total_pairs": sum(r["monomial_pairs"] for r in records)}


def projective_vectors(d, prime):
    ans = []
    for first in range(d):
        for tail in itertools.product(range(prime), repeat=d-first-1):
            ans.append([0] * first + [1] + list(tail))
    return np.asarray(ans, dtype=np.int64)


def check_rank_one_base():
    prime = 7  # Larger than every nonzero coefficient in these cases.
    records = []
    for rho in range(3, 6):
        vectors = projective_vectors(rho, prime)
        tensor = response_tensor(rho) % prime
        predicted_left = np.ones(len(vectors), dtype=bool)
        for b in range(rho):
            if b % 2 or b > rho - 2:
                predicted_left &= vectors[:, b] == 0
        predicted_right = np.all(vectors[:, 1:] == 0, axis=1)
        zero_count = 0
        for index, B in enumerate(vectors):
            left_map = np.einsum("dbz,b->dz", tensor, B) % prime
            actual_zero = np.all(left_map @ vectors.T % prime == 0, axis=0)
            predicted = predicted_left[index] & predicted_right
            assert np.array_equal(actual_zero, predicted), (rho, index)
            zero_count += int(np.count_nonzero(actual_zero))
        e = rho // 2
        assert zero_count == (prime ** e - 1) // (prime - 1)
        records.append({"rho": rho, "projective_vectors_per_factor": len(vectors),
                        "pairs_exhausted": len(vectors) ** 2,
                        "decomposable_projective_zeros": zero_count})
    return {"prime": prime, "records": records,
            "total_pairs": sum(r["pairs_exhausted"] for r in records)}


def check_inequalities():
    records = []
    count = 0
    for rho in range(47, 200001):
        a, s = 2 * rho + 3, rho + 1
        gamma = 4 * ((2 * a) // 5) - a
        k, t = (a + gamma) // 4, gamma - rho
        ell = t + 2
        c = 2 * rho - rho // 2 - 1
        assert gamma > 0 and (gamma + a) % 4 == 0
        assert 5 * gamma <= 3 * a < 5 * (gamma + 4)
        assert a - k >= gamma and gamma < 2 * s - 1
        assert gamma <= c
        assert 3 * t + 13 < rho and 7 * t + 25 < 3 * rho
        assert gamma + ell + 6 < 2 * k and 2 * ell + 3 < k
        assert 3 * ell - 1 < a
        assert 3 * t + 9 < rho and 7 * t + 13 < 3 * rho
        assert t <= rho - 1 and 3 * t - 1 < a
        assert k <= a and k - 1 <= (s - 1) ** 2
        count += 1
        if rho in (47, 48, 49, 51, 100, 499, 1000, 200000):
            records.append({"rho": rho, "a": a, "gamma_max": gamma,
                            "rank_stratum_codimension_bound": c,
                            "maximum_large_projection_first_levels": ell,
                            "rank_two_margin": 2*k-(gamma+ell+6),
                            "rank_one_margin": k-(2*ell+3)})
    return {"rho_min": 47, "rho_max": 200000, "cases": count,
            "scope": "Worst admissible gamma; all smaller values follow by monotonicity",
            "selected_records": records}


def literal_case(a, shape, higher_levels, seed, kind):
    """Build all radial rows and literal mixed corrections, then eliminate.

    Integer nodes are used here, not roots of Q_a. The control is therefore
    a separate finite actual-factor specialization; it does not assume the
    proposed sparse-root scalar response or the abstract Segre lemma.
    """
    frozen = load_frozen("next_round/root/verify_full_gamma_literal.py",
                         "frozen_literal_rank")
    assert frozen.PRIME == PRIME
    rank, kernel, rref = frozen.rank, frozen.kernel, frozen.rref
    s, rho = (a - 1) // 2, (a - 3) // 2
    gamma = 4 * ((2 * a) // 5) - a
    k = (a + gamma) // 4
    cells = [(0, b, c) for b, width in enumerate(shape) for c in range(width)]
    cells += list(higher_levels)
    assert len(cells) == gamma
    assert all(shape[i] >= shape[i+1] for i in range(len(shape)-1))
    cell_set = set(cells)
    assert len(cell_set) == gamma
    assert all((ii, bb, cc) in cell_set for i, b, c in cells
               for ii in range(i+1) for bb in range(b+1) for cc in range(c+1))
    n, E = sum(shape), len(higher_levels)
    ell = max(i for i, _, _ in cells) + 1
    rng = np.random.default_rng(seed)
    nodes = np.arange(1, a + 1, dtype=np.int64)
    alpha = rng.integers(0, PRIME, (a, ell), dtype=np.int64)
    alpha[:, 0] = 1
    assert rank(alpha) == ell
    assert rank(np.column_stack((alpha, nodes[:, None] * alpha % PRIME))) == 2 * ell
    assert rank(np.column_stack((alpha, (nodes * nodes)[:, None] * alpha % PRIME))) == 2 * ell
    null_alpha = kernel(alpha.T)
    X = rng.integers(0, PRIME, (k, null_alpha.shape[1]), dtype=np.int64)
    X = X @ null_alpha.T % PRIME
    assert rank(X) == k and not np.any(X @ alpha % PRIME)
    g = rng.integers(0, PRIME, (rho, rho), dtype=np.int64)
    h = rng.integers(0, PRIME, (rho, rho), dtype=np.int64)
    assert rank(g) == rank(h) == rho
    ybase = np.array([[pow(int(t), s+1+b, PRIME) for b in range(rho)]
                      for t in nodes], dtype=np.int64)
    zbase = np.array([[pow(int(t), 3+c, PRIME) for c in range(rho)]
                      for t in nodes], dtype=np.int64)
    ytail = np.column_stack((ybase @ g % PRIME, nodes ** 3 % PRIME))
    ztail = np.column_stack((zbase @ h % PRIME, nodes))
    H = np.zeros((4*k, a), dtype=np.int64)
    B = np.zeros((4*k, gamma), dtype=np.int64)
    radial_rank = 0
    correction_nonzero = 0
    for i in range(a):
        raw_rows, rhs_rows = [], []
        for l in range(a):
            if l == i:
                continue
            dy, dz = (ytail[l]-ytail[i]) % PRIME, (ztail[l]-ztail[i]) % PRIME
            dt = int(nodes[l]-nodes[i]) % PRIME
            ds = int(nodes[l]**2-nodes[i]**2) % PRIME
            raw_rows.append(list(dt*dz % PRIME) + list(ds*dy % PRIME)
                            + [dt*ds % PRIME])
            rhs_rows.append([(-int(alpha[i, level])*int(dy[b])*int(dz[c])) % PRIME
                             for level, b, c in cells])
        rr, piv = rref(np.column_stack((raw_rows, rhs_rows)), 2*s+1)
        assert len(piv) == a-1, (a, kind, "radial rank", i, len(piv))
        radial_rank += len(piv)
        free = [j for j in range(2*s+1) if j not in piv]
        assert len(free) == 1
        ker = np.zeros((2*s+1, 1), dtype=np.int64)
        ker[free, 0] = 1
        ker[piv] = -rr[:len(piv), free] % PRIME
        particular = np.zeros((2*s+1, gamma), dtype=np.int64)
        particular[piv] = rr[:len(piv), 2*s+1:]
        mix = np.zeros((4*k, 2*s+1), dtype=np.int64)
        corr = np.zeros((4*k, gamma), dtype=np.int64)
        for mu in range(k):
            x, t = int(X[mu, i]), int(nodes[i])
            mix[4*mu, s-1] = x
            mix[4*mu+1, s-1] = x*t % PRIME
            mix[4*mu+2, 2*s-1] = x
            mix[4*mu+3, 2*s-1] = x*t*t % PRIME
            for col, (level, b, c) in enumerate(cells):
                if c == s-1:
                    corr[4*mu+1, col] = x*int(alpha[i, level])*int(ytail[i, b]) % PRIME
                if b == s-1:
                    corr[4*mu+3, col] = x*int(alpha[i, level])*int(ztail[i, c]) % PRIME
        correction_nonzero += int(np.count_nonzero(corr))
        H[:, i:i+1] = mix @ ker % PRIME
        B = (B + mix @ particular + corr) % PRIME
    hom, aug = rank(H), rank(np.column_stack((H, B)))
    assert hom == a and aug == a+gamma, (a, kind, hom, aug, gamma)
    assert correction_nonzero == 0  # Every tested covector is reserved-reserved.
    data = {"nodes": nodes.tolist(), "X": X.tolist(), "alpha": alpha.tolist(),
            "B_change": g.tolist(), "C_change": h.tolist(), "cells": cells}
    factor_hash = hashlib.sha256(json.dumps(data, sort_keys=True,
                                           separators=(",", ":")).encode()).hexdigest()
    old_orientation_fails = max(shape[0], len(shape)) < n-rho+1
    return {"a": a, "rho": rho, "gamma": gamma, "k": k, "kind": kind,
            "shape": list(shape), "projection_cells": n, "extra_first_cells": E,
            "first_levels": ell, "old_reverse_ferrers_both_orientations_fail": old_orientation_fails,
            "surplus_cap_equality": 5*gamma == 3*a,
            "seed": seed, "radial_rank": radial_rank,
            "homogeneous_rank": hom, "augmented_rank": aug,
            "residual_rank": aug-hom, "nonzero_core_tail_corrections": correction_nonzero,
            "factor_sha256": factor_hash}


def main():
    for relative, digest in FROZEN.items():
        assert hashlib.sha256(source_path(relative).read_bytes()).hexdigest() == digest
    actual = check_actual_responses()
    print(json.dumps({"actual_response_pairs": actual["total_pairs"], "status": "PASS"}), flush=True)
    base = check_rank_one_base()
    print(json.dumps({"rank_one_pairs": base["total_pairs"], "status": "PASS"}), flush=True)
    arithmetic = check_inequalities()
    print(json.dumps({"inequality_cases": arithmetic["cases"], "status": "PASS"}), flush=True)
    cases = [
        (97, (8, 8, 8, 8, 8, 8, 7), (), 202612080401, "new_balanced_projection"),
        (105, (8, 8, 8, 8, 8, 8, 8, 5), ((1, 0, 0), (2, 0, 0)),
         202612080402, "cap_equality_balanced_with_first_levels"),
        (105, (25, 25), tuple((i, 0, 0) for i in range(1, 14)),
         202612080403, "cap_equality_maximum_first_levels"),
    ]
    literal = []
    for args in cases:
        record = literal_case(*args)
        literal.append(record)
        print(json.dumps(record), flush=True)
    assert all(r["old_reverse_ferrers_both_orientations_fail"] for r in literal[:2])
    result = {"status": "PASS", "scope": "Finite controls; uniform proof is in the accompanying note",
              "frozen_sources": FROZEN, "actual_response": actual,
              "rank_one_base": base, "uniform_inequalities": arithmetic,
              "literal_prime": PRIME, "literal_actual_systems": literal}
    path = HERE / "LINEAR_SURPLUS_CHECKS.json"
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "output": str(path),
                      "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}), flush=True)


if __name__ == "__main__":
    main()
