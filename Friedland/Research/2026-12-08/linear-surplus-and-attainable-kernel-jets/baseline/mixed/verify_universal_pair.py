"""Exact ordering checks for UNIVERSAL_PAIR_TRANSFER.md.

These checks support the matrix formulation. The abstract pencils are not
asserted to be actual Friedland residuals, and no original case is added.
Coordinate controls below reconstruct the actual rank-one equations.
"""
from pathlib import Path
import hashlib
import json
import numpy as np

ROOT = Path(__file__).resolve().parent


def rref(matrix, prime):
    a = np.array(matrix, dtype=np.int64, copy=True) % prime
    pivots = []
    for col in range(a.shape[1]):
        choices = np.flatnonzero(a[len(pivots):, col])
        if not len(choices):
            continue
        row = len(pivots)
        selected = row + int(choices[0])
        a[[row, selected]] = a[[selected, row]]
        a[row] = a[row] * pow(int(a[row, col]), -1, prime) % prime
        for other in range(a.shape[0]):
            if other != row and a[other, col]:
                a[other] = (a[other] - a[other, col] * a[row]) % prime
        pivots.append(col)
        if len(pivots) == a.shape[0]:
            break
    return a, pivots


def rank(a, prime):
    return len(rref(a, prime)[1])


def kernel(a, prime):
    reduced, pivots = rref(a, prime)
    free = [j for j in range(a.shape[1]) if j not in pivots]
    out = np.zeros((a.shape[1], len(free)), dtype=np.int64)
    for j, col in enumerate(free):
        out[col, j] = 1
        for i, pivot in enumerate(pivots):
            out[pivot, j] = -reduced[i, col] % prime
    return out


def coefficient(p0, p1, d):
    rows, cols = p0.shape
    out = np.zeros(((d + 1) * rows, d * cols), dtype=np.int64)
    for i in range(d):
        out[i*rows:(i+1)*rows, i*cols:(i+1)*cols] = p0
        out[(i+1)*rows:(i+2)*rows, i*cols:(i+1)*cols] = p1
    return out


def raw_j(c, m0, m1, receiver, d):
    h, e = m0.shape
    f, ell = c.shape[0], receiver.shape[1]
    out = np.zeros((d*f + (d+1)*h, d*e + (d+1)*ell),
                   dtype=np.int64)
    for i in range(d):
        out[i*f:(i+1)*f, i*e:(i+1)*e] = c
    out[d*f:, :d*e] = coefficient(m0, m1, d)
    for i in range(d+1):
        out[d*f+i*h:d*f+(i+1)*h, d*e+i*ell:d*e+(i+1)*ell] = -receiver
    return out


def sharp_abstract_controls(prime):
    checks = []
    for d in (1, 2, 3, 5, 8):
        p0 = np.zeros((d, d+1), dtype=np.int64)
        p1 = np.zeros_like(p0)
        for i in range(d):
            p0[i, i+1] = 1
            p1[i, i] = -1
        td = coefficient(p0, p1, d)
        assert td.shape == (d*(d+1), d*(d+1))
        assert rank(td, prime) == td.shape[1]
        longer = coefficient(p0, p1, d+1)
        assert longer.shape[1] - rank(longer, prime) == 1
        witness = np.eye(d+1, dtype=np.int64).ravel()
        assert not np.any(longer @ witness % prime)

        # A changing raw constraint kills v_0 away from mu=0. The other
        # receiver is actual in the linear-algebra example, but this is
        # explicitly not a realization by tensor-factor constraints.
        receiver = np.vstack([np.ones((1, 1), dtype=np.int64),
                              np.zeros((d, 1), dtype=np.int64)])
        m0 = np.vstack([np.arange(d+1, dtype=np.int64)[None, :], p0])
        m1 = np.vstack([np.arange(d+1, 2*d+2, dtype=np.int64)[None, :], p1])
        jumps = []
        for mu in (0, 1):
            c = np.zeros((1, d+1), dtype=np.int64)
            c[0, 0] = mu
            j = raw_j(c, m0, m1, receiver, d)
            assert rank(j, prime) == j.shape[1]
            jumps.append(dict(mu=mu, source_dimension=d+1-rank(c, prime),
                              raw_columns=j.shape[1], raw_rank=rank(j, prime)))
        bad_receiver = np.zeros_like(receiver)
        bad_j = raw_j(np.zeros((1, d+1), dtype=np.int64),
                      m0, m1, bad_receiver, d)
        assert rank(bad_j, prime) < bad_j.shape[1]
        checks.append(dict(d=d, coefficient_rank=rank(td, prime),
                           degree_d_kernel_dimension=1, jumps=jumps,
                           noninjective_receiver_rejected=True))
    return checks


def literal_pair_constraints(m, cells, own, first_dimension=2):
    """Own is a list of (label, actual first vector). Mixed label is zero."""
    e = first_dimension*m*m
    rows = []
    for r, s in cells:
        for first in range(first_dimension):
            row = np.zeros(e, dtype=np.int64)
            row[first*m*m+r*m+s] = 1
            rows.append(row)
    for label, x in own:
        r, s = cells[label]
        for varied_r in range(m):
            row = np.zeros(e, dtype=np.int64)
            for first in range(first_dimension):
                row[first*m*m+varied_r*m+s] = x[first]
            rows.append(row)
        for varied_s in range(m):
            row = np.zeros(e, dtype=np.int64)
            for first in range(first_dimension):
                row[first*m*m+r*m+varied_s] = x[first]
            rows.append(row)
    return np.array(rows, dtype=np.int64)


def literal_mixed(m, first):
    """Mixed y,z are e_0,e_0. Delete their zero radial coordinates."""
    out = np.zeros((2*m-2, 2*m*m), dtype=np.int64)
    for r in range(1, m):
        out[r-1, first*m*m+r*m] = 1
    for s in range(1, m):
        out[m-2+s, first*m*m+s] = 1
    return out


def coordinate_controls(prime):
    examples = [
        ("invisible_off_star", 2, [(0, 0)], []),
        ("two_dimensional_cell", 2, [(0, 0), (1, 1)], []),
        ("one_line_per_cell", 2, [(0, 0), (1, 1)], [(1, (1, 0))]),
        ("zero_kernel", 2, [(0, 0), (1, 1), (1, 1)],
         [(1, (1, 0)), (2, (0, 1))]),
        ("different_cell_lines", 3,
         [(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)],
         [(1, (1, 0)), (4, (0, 1))]),
    ]
    checks = []
    for name, m, cells, own in examples:
        c = literal_pair_constraints(m, cells, own)
        w = kernel(c, prime)
        m0, m1 = literal_mixed(m, 0), literal_mixed(m, 1)
        p0, p1 = m0 @ w % prime, m1 @ w % prime
        dims = {}
        for r in range(m):
            for s in range(m):
                first_constraints = []
                if (r, s) in cells:
                    first_constraints.extend([(1, 0), (0, 1)])
                for label, x in own:
                    rr, ss = cells[label]
                    if r == rr or s == ss:
                        first_constraints.append(x)
                a = np.array(first_constraints, dtype=np.int64).reshape(-1, 2)
                dims[(r, s)] = 2-rank(a, prime)
        assert sum(dims.values()) == w.shape[1]
        no_off_star = all(v == 0 for (r, s), v in dims.items() if r != 0 and s != 0)
        cell_at_most_one = all(v <= 1 for (r, s), v in dims.items()
                               if (r == 0) != (s == 0))
        for d in (1, 2):
            td = coefficient(p0, p1, d)
            predicted = no_off_star and (d == 1 or cell_at_most_one)
            actual = rank(td, prime) == td.shape[1]
            assert actual == predicted, (name, d, dims)
            j = raw_j(c, m0, m1, np.zeros((2*m-2, 0), dtype=np.int64), d)
            assert j.shape[1] - rank(j, prime) == td.shape[1] - rank(td, prime)
            checks.append(dict(name=name, m=m, d=d, actual_source_dimension=w.shape[1],
                               universal=actual, predicted=predicted,
                               raw_nullity=j.shape[1]-rank(j, prime),
                               coefficient_nullity=td.shape[1]-rank(td, prime)))
    return checks


def inactive_kernel_control(prime):
    """Generic target dimensions (2,0), but the inactive special kernel jumps."""
    m = 4
    cells = [(0, 0), (1, 1), (2, 2), (3, 3), (1, 1), (1, 1)]
    active_own = [(1, (1, 0)), (2, (0, 1)), (3, (1, 1))]
    inactive_own = [(4, (1,)), (5, (1,))]
    active = kernel(literal_pair_constraints(m, cells, active_own), prime)
    inactive = kernel(literal_pair_constraints(
        m, cells, inactive_own, first_dimension=1), prime)
    assert active.shape[1] == inactive.shape[1] == 6

    p0 = literal_mixed(m, 0) @ active % prime
    p1 = literal_mixed(m, 1) @ active % prime
    td = coefficient(p0, p1, 2)
    assert rank(td, prime) == td.shape[1]
    active_map = (p0 + 2*p1) % prime
    assert rank(active_map, prime) == 6
    inactive_map = literal_mixed(m, 0)[:, :m*m] @ inactive % prime
    combined = np.hstack([active_map, inactive_map])
    assert combined.shape == (6, 12)
    assert rank(combined, prime) == 6

    # Proven local formulas, not random rank extrapolations.
    active_generic = max(0, 2*m*m - 3*(m+m) - 2*(len(cells)-3))
    inactive_generic = max(0, (m-2)*(m-2) - (len(cells)-2))
    assert (active_generic, inactive_generic) == (2, 0)
    return dict(m=m, common_cells=cells,
                desired_generic_dimensions=[active_generic, inactive_generic],
                special_dimensions=[active.shape[1], inactive.shape[1]],
                active_universal_two_plane=True,
                active_full_special_rank=rank(active_map, prime),
                entire_special_columns=combined.shape[1],
                entire_special_rank=rank(combined, prime),
                entire_special_injectivity=False,
                purpose="Inactive desired-zero groups are outside the coordinate corollary")


def main():
    report = dict(scope="Exact formulation controls; no new Friedland case",
                  abstract_pencils_are_not_actual_factor_witnesses=True,
                  primes={})
    for prime in (101, 1009):
        report["primes"][str(prime)] = dict(
            sharp_abstract=sharp_abstract_controls(prime),
            literal_coordinate=coordinate_controls(prime),
            inactive_kernel=inactive_kernel_control(prime))
    report["proof_sha256"] = hashlib.sha256(
        (ROOT / "UNIVERSAL_PAIR_TRANSFER.md").read_bytes()).hexdigest()
    report["verifier_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (ROOT / "UNIVERSAL_PAIR_CHECKS.json").write_text(
        json.dumps(report, indent=2) + "\n")
    print(json.dumps(dict(status="PASS", primes=[101, 1009],
                          sharp_abstract=10, literal_coordinate=20,
                          inactive_kernel_negative=2,
                          scope=report["scope"])))


if __name__ == "__main__":
    main()
