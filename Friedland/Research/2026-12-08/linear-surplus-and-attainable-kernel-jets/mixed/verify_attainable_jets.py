"""Literal exact controls for attainable shared-factor mixed kernels.

All conormal matrices below are reconstructed from the actual factor
records. No independently prescribed receiver matrix is used.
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
        coeffs = a[:, col].copy()
        coeffs[row] = 0
        a = (a - coeffs[:, None] * a[row][None, :]) % prime
        pivots.append(col)
        if len(pivots) == a.shape[0]:
            break
    return a, pivots


def rank(matrix, prime):
    return len(rref(matrix, prime)[1])


def kernel(matrix, prime):
    a, pivots = rref(matrix, prime)
    free = [i for i in range(a.shape[1]) if i not in pivots]
    basis = np.zeros((a.shape[1], len(free)), dtype=np.int64)
    for j, col in enumerate(free):
        basis[col, j] = 1
        for row, pivot in enumerate(pivots):
            basis[pivot, j] = -a[row, col] % prime
    return basis


def determinant(matrix, prime):
    a = np.array(matrix, dtype=np.int64, copy=True) % prime
    assert a.shape[0] == a.shape[1]
    value = 1
    for col in range(a.shape[1]):
        choices = np.flatnonzero(a[col:, col])
        if not len(choices):
            return 0
        selected = col + int(choices[0])
        if selected != col:
            a[[col, selected]] = a[[selected, col]]
            value = -value
        pivot = int(a[col, col])
        value = value * pivot % prime
        a[col] = a[col] * pow(pivot, -1, prime) % prime
        for row in range(col + 1, a.shape[0]):
            a[row] = (a[row] - a[row, col] * a[col]) % prime
    return int(value % prime)


def unit(m, i):
    a = np.zeros(m, dtype=np.int64)
    a[i] = 1
    return a


def tensor_row(x, y, z):
    return np.kron(x, np.kron(y, z))


def record(group, x, y0, z0, y1=None, z1=None):
    m = len(y0)
    zero = np.zeros(m, dtype=np.int64)
    return dict(group=group, x=np.array(x, dtype=np.int64),
                y0=y0.copy(), z0=z0.copy(),
                y1=zero.copy() if y1 is None else y1.copy(),
                z1=zero.copy() if z1 is None else z1.copy())


def family(m, tight):
    assert m >= 4 and m % 2 == 0
    t, p, q = m - 2, m - 2, m - 1
    records = []
    for i in range(t):
        records.append(record(0, [1, i + 1], unit(m, i), unit(m, i)))
    records.append(record(-1, [1, 0], unit(m, p), unit(m, q)))
    if not tight:
        for i, j in ((p, p), (q, p), (q, q)):
            records.append(record(1, [1, len(records) + 1], unit(m, i), unit(m, j)))
        for i in range(0, t, 2):
            records.append(record(1, [1, len(records) + 1], unit(m, q),
                                  unit(m, i), z1=unit(m, i + 1)))
        for i in range(0, t, 2):
            records.append(record(1, [1, len(records) + 1], unit(m, i),
                                  unit(m, p), y1=unit(m, i + 1)))
    else:
        records.append(record(1, [1, len(records) + 1], unit(m, q), unit(m, p)))
        records.append(record(1, [1, len(records) + 1], unit(m, q),
                              unit(m, q), z1=unit(m, 0)))
        for i in range(2, t, 2):
            records.append(record(1, [1, len(records) + 1], unit(m, q),
                                  unit(m, i), z1=unit(m, i + 1)))
        records.append(record(1, [1, len(records) + 1], unit(m, p),
                              unit(m, p), y1=unit(m, 1)))
        for i in range(2, t, 2):
            records.append(record(1, [1, len(records) + 1], unit(m, i),
                                  unit(m, p), y1=unit(m, i + 1)))
        records.append(record(1, [1, len(records) + 1], unit(m, q),
                              unit(m, 1), y1=unit(m, 0), z1=unit(m, p)))
    assert sum(r['group'] == 0 for r in records) == m - 2
    assert sum(r['group'] == 1 for r in records) == m + (not tight)
    assert len(records) == 2*m - int(tight)
    return records


def evaluate(records, tau, prime, tails=None, tail_order=None):
    out = []
    for label, rec in enumerate(records):
        x = rec['x'].copy()
        y = rec['y0'] + tau * rec['y1']
        z = rec['z0'] + tau * rec['z1']
        if tails is not None and label in tails:
            dx, dy, dz = tails[label]
            factor = pow(tau, tail_order, prime)
            x = x + factor * dx
            y = y + factor * dy
            z = z + factor * dz
        out.append(dict(group=rec['group'], x=x % prime,
                        y=y % prime, z=z % prime))
    return out


def actual_constraints(records, group):
    m = len(records[0]['y'])
    rows = []
    for rec in records:
        for a in range(2):
            rows.append(tensor_row(unit(2, a), rec['y'], rec['z']))
    for rec in records:
        if rec['group'] == group:
            for j in range(m):
                rows.append(tensor_row(rec['x'], unit(m, j), rec['z']))
            for k in range(m):
                rows.append(tensor_row(rec['x'], rec['y'], unit(m, k)))
    return np.array(rows, dtype=np.int64)


def constraint_first_jet(records, group):
    """Differentiate the original factor products, not a reduced matrix."""
    m = len(records[0]['y0'])
    rows = []
    for rec in records:
        for a in range(2):
            rows.append(tensor_row(unit(2, a), rec['y1'], rec['z0']) +
                        tensor_row(unit(2, a), rec['y0'], rec['z1']))
    for rec in records:
        if rec['group'] == group:
            for j in range(m):
                rows.append(tensor_row(rec['x'], unit(m, j), rec['z1']))
            for k in range(m):
                rows.append(tensor_row(rec['x'], rec['y1'], unit(m, k)))
    return np.array(rows, dtype=np.int64)


def constraint_second_jet(records, group):
    m = len(records[0]['y0'])
    rows = []
    for rec in records:
        for a in range(2):
            rows.append(tensor_row(unit(2, a), rec['y1'], rec['z1']))
    for rec in records:
        if rec['group'] == group:
            rows.extend(np.zeros((2*m, 2*m*m), dtype=np.int64))
    return np.array(rows, dtype=np.int64)


def mixed_matrix(m, x):
    p, q = m - 2, m - 1
    rows = [tensor_row(x, unit(m, i), unit(m, q))
            for i in range(m) if i != p]
    rows += [tensor_row(x, unit(m, p), unit(m, j))
             for j in range(m) if j != q]
    return np.array(rows, dtype=np.int64)


def cell_column(m, first_covector, i, j):
    return tensor_row(first_covector, unit(m, i), unit(m, j))


def tight_basis(m, tau):
    """The explicitly saturated kernel basis in equation (2)."""
    t, p, q = m - 2, m - 2, m - 1
    columns = []
    for i in range(t):
        wi = np.array([-i - 1, 1], dtype=np.int64)
        columns.append(cell_column(m, wi, i, q))
    for i in range(t):
        wi = np.array([-i - 1, 1], dtype=np.int64)
        columns.append(cell_column(m, wi, p, i))
    w1 = np.array([-1, 1], dtype=np.int64)
    w2 = np.array([-2, 1], dtype=np.int64)
    columns.append(cell_column(m, w1, q, 0) - tau*cell_column(m, w1, q, q))
    columns.append(cell_column(m, w2, 1, p) - tau*cell_column(m, w2, p, p))
    return np.array(columns, dtype=np.int64).T


def first_obstruction(c0, c1, prime):
    left = kernel(c0.T, prime).T
    return kernel(np.vstack([c0, left @ c1 % prime]), prime)


def second_obstruction(c0, c1, c2, prime):
    """Projection onto v0 of compatible (v0,v1,v2) source jets."""
    e = c0.shape[1]
    left = kernel(c0.T, prime).T
    equations = np.vstack([
        np.hstack([c0, np.zeros_like(c0)]),
        np.hstack([c1, c0]),
        np.hstack([left @ c2 % prime, left @ c1 % prime])])
    compatible = kernel(equations, prime)
    return compatible[:e]


def original_minor_valuation(records, m, tight, prime):
    """An original augmented minor, modulo constant own+mixed pivots.

    The quotient basis is obtained from literal original equations. The
    determinant identity is checked at more points than its degree bound.
    """
    base_records = [rec for rec in records if rec['group'] != 1]
    base = actual_constraints(evaluate(base_records, 0, prime), 0)
    quotient = kernel(np.vstack([base, mixed_matrix(m, unit(2, 0))]), prime)
    assert quotient.shape[1] == 2*m
    degree_bound = 2*m if tight else 2*(m-2)
    valuation = m if tight else m-2
    values = []
    for tau in range(degree_bound + 1):
        actual = evaluate(records, tau, prime)
        rows = []
        for rec in actual:
            if rec['group'] == 1:
                for a in range(2):
                    rows.append(tensor_row(unit(2, a), rec['y'], rec['z']))
        if not tight:
            rows = [rows[i] for i in [1, 2, 3, 5] + list(range(6, len(rows)))]
        matrix = np.array(rows, dtype=np.int64) @ quotient % prime
        assert matrix.shape == (2*m, 2*m)
        values.append(determinant(matrix, prime))
    leading = values[1]
    assert leading != 0
    for tau, value in enumerate(values):
        assert value == leading * pow(tau, valuation, prime) % prime
    return dict(valuation=valuation, leading_coefficient=leading,
                degree_bound=degree_bound, interpolation_points=len(values),
                monomial_identity_verified=True)


def control(m, tight, prime):
    records = family(m, tight)
    e = 2*m*m
    t = m - 2
    desired = 2*m - (2 if tight else 4)
    m0 = mixed_matrix(m, unit(2, 0))
    m1 = mixed_matrix(m, unit(2, 1))
    c0 = actual_constraints(evaluate(records, 0, prime), 0) % prime
    c1 = constraint_first_jet(records, 0) % prime
    k0 = kernel(c0, prime)
    special_expected = 3*m - 5 if tight else 3*t
    assert k0.shape[1] == special_expected
    common = kernel(np.vstack([c0, m0, m1]), prime)
    assert common.shape[1] == (m - 1 if tight else t)
    # Any nonzero common vector is a constant polynomial kernel. Thus T_d
    # and the original special J_d fail for every positive degree budget.
    assert common.shape[1] > 0
    k1 = first_obstruction(c0, c1, prime)
    checks = dict(m=m, tight=tight, prime=prime,
                  total_marks=len(records), active_generic_dimension=desired,
                  active_special_dimension=k0.shape[1],
                  special_common_invisible_dimension=common.shape[1],
                  first_obstruction_dimension=k1.shape[1])
    if not tight:
        assert k1.shape[1] == desired
        assert rank(m0 @ k1 % prime, prime) == desired
        checks['first_obstruction_mixed_rank'] = desired
    else:
        assert k1.shape[1] == desired + 1
        c2 = constraint_second_jet(records, 0) % prime
        second = second_obstruction(c0, c1, c2, prime)
        assert rank(second, prime) == desired
        b0 = tight_basis(m, 0)
        assert rank(b0, prime) == desired
        assert not np.any(c0 @ b0 % prime)
        ordinary = rank(m0 @ b0 % prime, prime)
        assert ordinary == desired - 2
        checks['saturated_limit_ordinary_mixed_rank'] = ordinary
        checks['ordinary_limit_injectivity_negative_control'] = True
        checks['receiver_jet_rank'] = desired
        checks['second_source_obstruction_dimension'] = desired
        assert rank(np.column_stack([second, b0]), prime) == desired
    checks['original_augmented_minor'] = original_minor_valuation(records, m, tight, prime)
    nonzero = []
    for tau in (1, 2, 7):
        actual = evaluate(records, tau, prime)
        c = actual_constraints(actual, 0) % prime
        assert e - rank(c, prime) == desired
        assert rank(np.vstack([c, m0]), prime) == e
        if tight:
            b = tight_basis(m, tau)
            assert not np.any(c @ b % prime)
            assert rank(b, prime) == desired
            mat = m0 @ b % prime
            expected = pow(tau, 2, prime) * 2
            for lam in range(1, t + 1):
                expected = expected * pow(lam, 2, prime) % prime
            det = determinant(mat, prime)
            assert det in (expected % prime, -expected % prime)
            # Two rows correspond to core-star values (q,q) and (p,p).
            row_labels = [(i, m-1) for i in range(m) if i != m-2]
            row_labels += [(m-2, j) for j in range(m) if j != m-1]
            regularized = mat.copy()
            for row, cell in enumerate(row_labels):
                if cell in ((m-1, m-1), (m-2, m-2)):
                    regularized[row] = regularized[row] * pow(tau, -1, prime) % prime
            assert rank(regularized, prime) == desired
            if nonzero:
                assert np.array_equal(regularized, reference_regularized)
            reference_regularized = regularized
        nonzero.append(dict(tau=tau, active_dimension=desired,
                            active_augmented_rank=e))
    checks['unperturbed_nonzero_arc'] = nonzero
    # Actual common-factor completion: all first-only rows use these same
    # perturbed y,z entries, also used by group 1's full own tangents.
    rng = np.random.default_rng(8741 + 97*m + 11*prime + int(tight))
    tails = {}
    for label, rec in enumerate(records):
        if rec['group'] == 1:
            tails[label] = (rng.integers(0, prime, size=2, dtype=np.int64),
                            rng.integers(0, prime, size=m, dtype=np.int64),
                            rng.integers(0, prime, size=m, dtype=np.int64))
    # Choose one prescribed parameter, with no rank-driven retries.
    tau = 1
    completed = evaluate(records, tau, prime, tails=tails, tail_order=m+1)
    ca = actual_constraints(completed, 0) % prime
    ci = actual_constraints(completed, 1) % prime
    actual_da = e - rank(ca, prime)
    actual_di = e - rank(ci, prime)
    assert actual_da == desired
    assert actual_di == 0
    assert rank(np.vstack([ca, m0]), prime) == e
    special_inactive = e - rank(actual_constraints(evaluate(records, 0, prime), 1), prime)
    if m >= 6:
        assert special_inactive > 0
    checks['shared_higher_tail_completion'] = dict(
        tau=tau, tail_order=m+1, active_dimension=actual_da,
        inactive_generic_sample_dimension=actual_di,
        inactive_special_dimension=special_inactive,
        active_augmented_rank=e,
        total_tensor_conormal_dimension=0,
        fixed_seed=8741+97*m+11*prime+int(tight), retries=0)
    return checks


def main():
    cases = []
    for prime in (101, 1009):
        for m in (4, 6, 8, 10):
            for tight in (False, True):
                result = control(m, tight, prime)
                cases.append(result)
                print(f"PASS p={prime} m={m} tight={tight} "
                      f"d={result['active_generic_dimension']} "
                      f"special={result['active_special_dimension']}", flush=True)
    source_names = ['ATTAINABLE_KERNEL_JETS.md', 'verify_attainable_jets.py']
    result = dict(
        status='all controls passed', exact_cases=len(cases),
        unperturbed_nonzero_arc_samples=3*len(cases),
        actual_shared_higher_tail_samples=len(cases),
        new_unresolved_friedland_cases=0,
        scope='symbolic structural criteria and two infinite actual A4 control families',
        sources={name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
                 for name in source_names},
        cases=cases)
    (ROOT/'ATTAINABLE_JET_CHECKS.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'cases'}, indent=2), flush=True)


if __name__ == '__main__':
    main()
