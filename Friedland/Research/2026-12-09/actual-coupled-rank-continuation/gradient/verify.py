"""Actual one-own-direction carriers and kernel spans; no rank retries."""
from pathlib import Path
from random import Random
import hashlib
import json
import numpy as np

HERE = Path(__file__).resolve().parent
PRIMES = (1009, 1013)


def kernel(matrix, prime):
    original = np.array(matrix, dtype=np.int64) % prime
    a = original.copy()
    if prime == PRIMES[1]:
        a = a[::-1].copy()
    pivots = []
    for col in range(a.shape[1]):
        row = len(pivots)
        hits = np.flatnonzero(a[row:, col])
        if not hits.size:
            continue
        other = row + int(hits[0])
        a[[row, other]] = a[[other, row]]
        a[row] = a[row] * pow(int(a[row, col]), -1, prime) % prime
        coeff = a[:, col].copy()
        coeff[row] = 0
        a = (a - coeff[:, None] * a[row]) % prime
        pivots.append(col)
        if len(pivots) == a.shape[0]:
            break
    free = [j for j in range(a.shape[1]) if j not in pivots]
    basis = np.zeros((a.shape[1], len(free)), dtype=np.int64)
    for j, col in enumerate(free):
        basis[col, j] = 1
        basis[pivots, j] = -a[:len(pivots), col] % prime
    assert not np.any(original @ basis % prime)
    return basis, len(pivots)


def coordinate(n, indices):
    return [int(j in indices) for j in range(n)]


def chain_pairs(a, b, t):
    """Literal probes in Theorem 2, with fixed colors indexed 0,1,2,3."""
    assert t >= 5 and t % 2 == 1
    pairs = [(coordinate(a, [j]), coordinate(b, [j])) for j in range(t)]
    external = [(coordinate(a, [i]), coordinate(b, [j]))
                for i in range(t, a) for j in range(t, b)]
    groups = [('row', j) for j in range(t, b)]
    groups += [('column', i) for i in range(t, a)]
    size = len(groups)
    assert size % 2 == 1 and size >= 3
    patterns = [None] * size
    triples = []
    for count, left in enumerate(range(0, size-2, 2)):
        i, j, k, h = ((0, 2, 1, 3) if count % 2 == 0 else (3, 1, 2, 0))
        new = [[(i, j, True), (k, h, False)],
               [(i, h, True), (k, j, True)],
               [(k, h, True), (i, j, False)]]
        for offset, pattern in enumerate(new):
            pos = left + offset
            if patterns[pos] is not None:
                key = lambda item: (tuple(sorted(item[:2])), item[2])
                assert sorted(map(key, patterns[pos])) == sorted(map(key, pattern))
            patterns[pos] = pattern
        triples.append((left, i, k))
    for (kind, index), pattern in zip(groups, patterns):
        pattern += [(i, i+1, False) for i in range(4, t-1, 2)]
        for i, j, active in pattern:
            selected = [i, j] + ([t-1] if active else [])
            if kind == 'row':
                external.append((coordinate(a, selected), coordinate(b, [index])))
            else:
                external.append((coordinate(a, [index]), coordinate(b, selected)))
    for left, i, k in triples:
        y_indices = [i, k]
        z_indices = [i, k]
        for kind, index in groups[left:left+3]:
            (z_indices if kind == 'row' else y_indices).append(index)
        external.append((coordinate(a, y_indices), coordinate(b, z_indices)))
    expected = (2*a*b-t*(a+b)-1)//2
    assert len(external) == expected
    return pairs + external, t


def run(shape, prime, mode):
    a, b, c, t = shape
    r = c*t//2+1
    length = a+b-2
    s = a+b-2*t
    assert 2*a*b-t*(a+b+c-2)-2 == 1
    if mode == 'chain':
        pairs, distinguished = chain_pairs(a, b, t)
        assert len(pairs) == r
    else:
        rng = Random(81423+10000*a+100*b+c)
        pairs = [([rng.randrange(1, 98) for _ in range(a)],
                  [rng.randrange(1, 98) for _ in range(b)]) for _ in range(r)]
        distinguished = r-1
    y = np.array([v[0] for v in pairs], dtype=np.int64)
    z = np.array([v[1] for v in pairs], dtype=np.int64)
    slopes = list(range(2, t+1))
    rows = []
    for j in range(r):
        for h in range(2):
            block = np.zeros((2, a, b), dtype=np.int64)
            block[h] = np.outer(y[j], z[j])
            rows.append(block.ravel())
    for j, slope in enumerate(slopes):
        x = np.array([1, slope], dtype=np.int64)
        for u in range(a):
            block = np.zeros((2, a, b), dtype=np.int64)
            block[:, u, :] = np.outer(x, z[j])
            rows.append(block.ravel())
        for v in range(b):
            block = np.zeros((2, a, b), dtype=np.int64)
            block[:, :, v] = np.outer(x, y[j])
            rows.append(block.ravel())
    initial, _ = kernel(rows, prime)
    assert initial.shape[1] == length+1
    cross_rows = []
    for j in range(t-1):
        for first, second in [(j, t-1), (t-1, j)]:
            for h in range(2):
                block = np.zeros((2, a, b), dtype=np.int64)
                block[h] = np.outer(y[first], z[second])
                cross_rows.append(block.ravel())
    carrier_coordinates, cross_rank = kernel(np.array(cross_rows) @ initial % prime, prime)
    assert cross_rank == 2*(t-1)
    carrier = initial @ carrier_coordinates % prime
    assert carrier.shape[1] == s+1

    def evaluations(j, h):
        result = []
        for u in range(a):
            block = np.zeros((2, a, b), dtype=np.int64)
            block[h, u, :] = z[j]
            result.append(block.ravel())
        for v in range(b):
            block = np.zeros((2, a, b), dtype=np.int64)
            block[h, :, v] = y[j]
            result.append(block.ravel())
        return np.array(result) @ carrier % prime

    pencil0 = evaluations(t-1, 0)
    pencil1 = evaluations(t-1, 1)
    assert kernel(np.concatenate([pencil0, pencil1], axis=1), prime)[1] == s
    gradients = [evaluations(distinguished, h) for h in range(2)]
    carrier_gradient_rank = kernel(np.concatenate(gradients, axis=1), prime)[1]
    sampled = []
    outputs = []
    for moving in range(20, 20+length+2):
        line, _ = kernel(pencil0+moving*pencil1, prime)
        assert line.shape[1] == 1
        sampled.append(line[:, 0])
        outputs.extend(matrix @ line[:, 0] % prime for matrix in gradients)
    line_span = kernel(np.array(sampled).T, prime)[1]
    gradient_span = kernel(np.array(outputs).T, prime)[1]
    assert gradient_span <= min(length, 2*(s+1))
    if t >= 5:
        assert line_span == s+1
        assert gradient_span == carrier_gradient_rank
    if mode == 'fixed' and t >= 5:
        assert gradient_span == min(length, 2*(s+1))
        assert gradient_span >= c//2
    if t == 3:
        assert line_span == gradient_span == 2
    factor_payload = {'long_pairs': pairs, 'fixed_own_slopes': slopes,
                      'moving_range': [20, 20+length+1], 'distinguished': distinguished}
    factors_hash = hashlib.sha256(json.dumps(factor_payload, separators=(',', ':')).encode()).hexdigest()
    record = {'mode': mode, 'shape': [a, b, c], 't': t, 'r': r,
              'modulus': prime, 'blocks': c//2, 'L': length, 's': s,
              'initial_kernel_dimension': initial.shape[1],
              'cross_rank': cross_rank, 'carrier_dimension': s+1,
              'kernel_line_span': line_span, 'gradient_span': gradient_span,
              'carrier_gradient_rank': carrier_gradient_rank,
              'factor_sha256': factors_hash}
    print(json.dumps(record), flush=True)
    return record


def all_own_control(prime):
    """One unchanged tuple checks the full carrier-sum argument."""
    a, b, c, t = 7, 12, 16, 5
    r = c*t//2+1
    length, s = a+b-2, a+b-2*t
    rng = Random(81423+10000*a+100*b+c)
    pairs = [([rng.randrange(1, 98) for _ in range(a)],
              [rng.randrange(1, 98) for _ in range(b)]) for _ in range(r)]
    y = np.array([v[0] for v in pairs], dtype=np.int64)
    z = np.array([v[1] for v in pairs], dtype=np.int64)
    scalar_rows = [np.outer(y[j], z[j]).ravel() for j in range(r)]
    scalar_rows += [np.outer(y[i], z[j]).ravel()
                    for i in range(t) for j in range(t)]
    scalar, _ = kernel(scalar_rows, prime)
    number = (t*s+1)//2
    assert scalar.shape[1] == number
    total = np.zeros((2*a*b, 2*number), dtype=np.int64)
    total[:a*b, :number] = scalar
    total[a*b:, number:] = scalar

    def evaluate(j, h):
        rows = []
        for u in range(a):
            block = np.zeros((2, a, b), dtype=np.int64)
            block[h, u, :] = z[j]
            rows.append(block.ravel())
        for v in range(b):
            block = np.zeros((2, a, b), dtype=np.int64)
            block[h, :, v] = y[j]
            rows.append(block.ravel())
        return np.array(rows) @ total % prime

    slopes = list(range(2, t+2))
    pencils = [(evaluate(j, 0), evaluate(j, 1)) for j in range(t)]
    blocks = [u+slopes[j]*v for j, (u, v) in enumerate(pencils)]
    assert kernel(np.concatenate(blocks, axis=0), prime)[0].shape[1] == 1
    carrier_bases, line_vectors = [], []
    dimensions, spans = [], []
    output_vectors = []
    mixed = [evaluate(r-1, h) for h in range(2)]
    for j, (first, second) in enumerate(pencils):
        others = np.concatenate([block for index, block in enumerate(blocks)
                                 if index != j], axis=0)
        carrier, _ = kernel(others, prime)
        assert carrier.shape[1] == s+1
        carrier_bases.append(carrier)
        dimensions.append(carrier.shape[1])
        family = []
        for moving in range(20, 20+length+2):
            line, _ = kernel(np.concatenate([others, first+moving*second], axis=0), prime)
            assert line.shape[1] == 1
            family.append(line[:, 0])
            output_vectors.extend(matrix @ line[:, 0] % prime for matrix in mixed)
        vectors = np.array(family).T
        line_vectors.append(vectors)
        spans.append(kernel(vectors, prime)[1])
        assert spans[-1] == s+1
    carrier_sum_rank = kernel(np.concatenate(carrier_bases, axis=1), prime)[1]
    all_line_rank = kernel(np.concatenate(line_vectors, axis=1), prime)[1]
    gradient_rank = kernel(np.array(output_vectors).T, prime)[1]
    scalar_gradient_rank = kernel(mixed[0][:, :number], prime)[1]
    assert carrier_sum_rank == all_line_rank == 2*number
    assert gradient_rank == scalar_gradient_rank == length
    record = {'shape': [a, b, c], 't': t, 'modulus': prime,
              'scalar_V_dimension': number, 'H_dimension': 2*number,
              'carrier_dimensions': dimensions, 'one_slope_kernel_spans': spans,
              'carrier_sum_rank': carrier_sum_rank, 'all_kernel_lines_span': all_line_rank,
              'all_own_gradient_span': gradient_rank,
              'scalar_gradient_rank': scalar_gradient_rank,
              'factor_sha256': hashlib.sha256(json.dumps(
                  {'pairs': pairs, 'base_own_slopes': slopes},
                  separators=(',', ':')).encode()).hexdigest()}
    print(json.dumps({'all_own_control': record}), flush=True)
    return record


if __name__ == '__main__':
    records = []
    for shape in [(7, 12, 16, 5), (10, 11, 12, 7),
                  (12, 17, 54, 5), (4, 9, 12, 3)]:
        for prime in PRIMES:
            records.append(run(shape, prime, 'fixed'))
    for prime in PRIMES:
        records.append(run((7, 12, 16, 5), prime, 'chain'))
    for first, second in zip(records[::2], records[1::2]):
        assert first['factor_sha256'] == second['factor_sha256']
    all_own = [all_own_control(prime) for prime in PRIMES]
    assert all_own[0]['factor_sha256'] == all_own[1]['factor_sha256']
    report = {'status': 'PASS', 'rank_dependent_retries': 0,
              'same_integer_factors_at_both_primes': True,
              'global_original_jacobian_assembled': False,
              'uniform_all_own_attainable_gradient_span_proved': True,
              'canonical_even_residual_one_t_ge_5_completed': True,
              'full_conjecture_proved': False,
              'proof_sha256': hashlib.sha256((HERE/'PROOF.md').read_bytes()).hexdigest(),
              'code_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'records': records, 'all_own_controls': all_own}
    (HERE/'VERIFICATION.json').write_text(json.dumps(report, indent=2)+'\n')
