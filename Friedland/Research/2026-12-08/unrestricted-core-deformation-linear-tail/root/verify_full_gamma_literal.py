"""Independent finite controls from the literal, uneliminated head equations.

The full theorem is proved symbolically in geometry/FULL_GAMMA_STAR_CORE.md.
This script does not substitute its predicted residual matrix. It constructs
all a(a-1) radial equations and both actual core-tail corrections, eliminates
only those actual radial rows, and ranks the remaining augmented matrix.
Integer nodes are used; no sparse-root response identity is assumed.
"""
from pathlib import Path
import hashlib
import json
import numpy as np

HERE = Path(__file__).resolve().parent
PRIME = 1000003


def rref(mat, columns):
    mat = np.asarray(mat, dtype=np.int64).copy() % PRIME
    pivots = []
    row = 0
    for col in range(columns):
        available = np.flatnonzero(mat[row:, col])
        if not len(available):
            continue
        pivot = row + int(available[0])
        mat[[row, pivot]] = mat[[pivot, row]]
        mat[row] = mat[row] * pow(int(mat[row, col]), -1, PRIME) % PRIME
        coeff = mat[:, col].copy()
        coeff[row] = 0
        mat = (mat - coeff[:, None] * mat[row][None, :]) % PRIME
        pivots.append(col)
        row += 1
        if row == len(mat):
            break
    return mat, pivots


def rank(mat):
    return len(rref(mat, mat.shape[1])[1])


def kernel(mat):
    rr, piv = rref(mat, mat.shape[1])
    free = [i for i in range(mat.shape[1]) if i not in piv]
    out = np.zeros((mat.shape[1], len(free)), dtype=np.int64)
    out[free, np.arange(len(free))] = 1
    out[piv] = -rr[:len(piv), free] % PRIME
    assert not np.any(mat @ out % PRIME)
    return out


def make_case(a, kind, seed, legacy_assignment=False):
    s = (a - 1) // 2
    rho = s - 1
    j = s % 4
    k = (3 * s + j) // 4
    gamma = 4 * k - a
    nodes = np.arange(1, a + 1, dtype=np.int64)
    rng = np.random.default_rng(seed)
    if kind == 'reserved_first_axis':
        cells = [(i, 0, 0) for i in range(gamma)]
    elif kind == 'reserved_extra_first':
        n = s - 2
        cells = [(0, 0, c) for c in range(n)]
        cells += [(i, 0, 0) for i in range(1, gamma - n + 1)]
    elif kind == 'reserved_full_projection':
        cells = [(0, 0, c) for c in range(rho)]
        cells += [(0, 1, c) for c in range(gamma - rho)]
    elif kind.startswith('stripe'):
        assert j >= 1
        cells = [(0, b, 0) for b in range(s)]
        extras = gamma - s
        if kind == 'stripe_first_chain':
            cells += [(i, 0, 0) for i in range(1, extras + 1)]
        elif kind == 'stripe_first_row':
            cells += [(1, b, 0) for b in range(extras)]
        elif kind == 'stripe_C_chain':
            cells += [(0, 0, c) for c in range(1, extras + 1)]
        elif kind == 'stripe_C_row':
            cells += [(0, b, 1) for b in range(extras)]
        elif kind == 'stripe_split':
            assert extras == 2
            cells += [(1, 0, 0), (0, 0, 1)]
        else:
            raise ValueError(kind)
    else:
        raise ValueError(kind)
    assert len(cells) == gamma
    cell_set = set(cells)
    assert all((ii, bb, cc) in cell_set for i, b, c in cells
               for ii in range(i + 1) for bb in range(b + 1)
               for cc in range(c + 1))
    ell = max(i for i, _, _ in cells) + 1
    alpha = rng.integers(0, PRIME, (a, ell), dtype=np.int64)
    alpha[:, 0] = 1
    assert rank(alpha) == ell
    null_alpha = kernel(alpha.T)
    X = rng.integers(0, PRIME, (k, null_alpha.shape[1]), dtype=np.int64)
    X = X @ null_alpha.T % PRIME
    assert rank(X) == k and not np.any(X @ alpha % PRIME)
    # All reserved coordinates receive distinct inherited powers. The stripe
    # uses C0=4; the other cases use an independent literal monomial witness.
    yp = list(range(s + 1, 2 * s)) + [3]
    zp = list(range(4, s + 2)) + [3, 1]
    if kind == 'reserved_full_projection' and not legacy_assignment:
        # Full width uses L=3. The proved assignment shifts all selected
        # B offsets by one so that its b=1 coefficient is nonzero.
        chosen = [s + 2] + ([s + 2 + j] if j else [])
        yp = chosen + [e for e in range(s + 1, 2 * s)
                       if e not in chosen] + [3]
        zp = list(range(s + 1, 2, -1)) + [1]
    if kind.startswith('stripe'):
        yp = list(range(a - 2, s, -1)) + [3]
        if not legacy_assignment:
            projection = {(b, c) for _, b, c in cells if b < rho}
            selected = [4]
            for c in range(1, max(c for _, c in projection) + 1):
                height = sum(cc == c for _, cc in projection)
                selected.append(selected[-1] + height)
            zp = selected + [e for e in range(3, s + 2)
                             if e not in selected] + [1]
    ytail = np.array([[pow(int(t), e, PRIME) for e in yp]
                     for t in nodes], dtype=np.int64)
    ztail = np.array([[pow(int(t), e, PRIME) for e in zp]
                     for t in nodes], dtype=np.int64)
    assert ytail.shape == ztail.shape == (a, s)
    H = np.zeros((4 * k, a), dtype=np.int64)
    B = np.zeros((4 * k, gamma), dtype=np.int64)
    radial_rank = 0
    correction_nonzero = 0
    for i in range(a):
        raw_rows, rhs_rows = [], []
        for l in range(a):
            if l == i:
                continue
            dy = (ytail[l] - ytail[i]) % PRIME
            dz = (ztail[l] - ztail[i]) % PRIME
            dt = int(nodes[l] - nodes[i]) % PRIME
            ds = int(nodes[l] ** 2 - nodes[i] ** 2) % PRIME
            raw_rows.append(list(dt * dz % PRIME) + list(ds * dy % PRIME)
                            + [dt * ds % PRIME])
            rhs_rows.append([(-int(alpha[i, level]) * int(dy[b])
                              * int(dz[c])) % PRIME
                             for level, b, c in cells])
        raw = np.column_stack((raw_rows, rhs_rows))
        rr, piv = rref(raw, 2 * s + 1)
        assert len(piv) == a - 1
        radial_rank += len(piv)
        free = [col for col in range(2 * s + 1) if col not in piv]
        assert len(free) == 1
        ker = np.zeros((2 * s + 1, 1), dtype=np.int64)
        ker[free, 0] = 1
        ker[piv] = -rr[:len(piv), free] % PRIME
        particular = np.zeros((2 * s + 1, gamma), dtype=np.int64)
        particular[piv] = rr[:len(piv), 2 * s + 1:]
        mix = np.zeros((4 * k, 2 * s + 1), dtype=np.int64)
        corr = np.zeros((4 * k, gamma), dtype=np.int64)
        for mu in range(k):
            x = int(X[mu, i])
            t = int(nodes[i])
            mix[4 * mu, s - 1] = x
            mix[4 * mu + 1, s - 1] = x * t % PRIME
            mix[4 * mu + 2, 2 * s - 1] = x
            mix[4 * mu + 3, 2 * s - 1] = x * t * t % PRIME
            for col, (level, b, c) in enumerate(cells):
                if c == s - 1:
                    corr[4 * mu + 1, col] = (
                        x * int(alpha[i, level]) * int(ytail[i, b])) % PRIME
                if b == s - 1:
                    corr[4 * mu + 3, col] = (
                        x * int(alpha[i, level]) * int(ztail[i, c])) % PRIME
        correction_nonzero += int(np.count_nonzero(corr))
        H[:, i:i+1] = mix @ ker % PRIME
        B = (B + mix @ particular + corr) % PRIME
    hom = rank(H)
    aug = rank(np.column_stack((H, B)))
    if legacy_assignment:
        assert hom == a and aug == a + gamma - 1, (a, kind, hom, aug, gamma)
    else:
        assert hom == a and aug == a + gamma, (a, kind, hom, aug, gamma)
    assert (correction_nonzero > 0) == kind.startswith('stripe')
    data = {'nodes': nodes.tolist(), 'X': X.tolist(), 'alpha': alpha.tolist(),
            'Y_powers': yp, 'Z_powers': zp, 'cells': cells}
    return {'a': a, 's': s, 'k': k, 'gamma': gamma, 'kind': kind,
            'assignment': 'legacy_negative_control' if legacy_assignment else 'proved',
            'seed': seed, 'radial_rank': radial_rank,
            'homogeneous_rank': hom, 'augmented_rank': aug,
            'residual_rank': aug - hom,
            'nonzero_core_tail_corrections': correction_nonzero,
            'factor_sha256': hashlib.sha256(json.dumps(data, sort_keys=True,
                                      separators=(',', ':')).encode()).hexdigest()}


def main():
    choices = [(a, kind) for a in (49, 51, 53, 55)
               for kind in ('reserved_first_axis', 'reserved_extra_first',
                            'reserved_full_projection')]
    choices += [(51, 'stripe_first_chain'), (53, 'stripe_first_chain'),
                (53, 'stripe_C_chain')]
    choices += [(55, kind) for kind in ('stripe_first_chain', 'stripe_first_row',
                        'stripe_C_chain', 'stripe_C_row', 'stripe_split')]
    records = []
    for index, (a, kind) in enumerate(choices):
        result = make_case(a, kind, 202612080000 + index)
        records.append(result)
        print(json.dumps(result), flush=True)
    negatives = [make_case(49, 'reserved_full_projection', 202612080002, True),
                 make_case(55, 'stripe_C_row', 202612080018, True)]
    output = {'status': 'PASS', 'prime': PRIME, 'systems': len(records),
              'records': records,
              'negative_controls': negatives,
              'negative_control_explanation': 'Unshifted power3 creates an actual zero column; noncumulative stripe powers duplicate a response degree. Both lose exactly one rank. The proved assignment repairs both without retries.',
              'equations': 'All literal radial rows and both mixed core-tail corrections',
              'lifting': 'Kernel pivot denominators are units modulo the stated prime; the same rational parameterization lifts the witnessed nonzero minors to characteristic zero.',
              'scope': 'Finite independent controls of actual equations, not an extrapolated proof for all dimensions.'}
    (HERE / 'FULL_GAMMA_LITERAL_CHECKS.json').write_text(
        json.dumps(output, indent=2) + '\n')


if __name__ == '__main__':
    main()
