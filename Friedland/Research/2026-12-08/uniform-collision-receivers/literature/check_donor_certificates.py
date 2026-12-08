"""Independent literal row reconstruction for the fixed donor certificates."""
from pathlib import Path
import hashlib
import json
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'matrix' / 'TAGGED_CROSS_TEMPLATE_CHECKS.json'


def rank(rows, prime):
    basis = {}
    for row in rows:
        vector = np.asarray(row, dtype=np.int64).copy() % prime
        for i in sorted(basis):
            if vector[i]:
                vector = (vector - int(vector[i]) * basis[i]) % prime
        support = np.flatnonzero(vector)
        if len(support):
            pivot = int(support[0])
            basis[pivot] = vector * pow(int(vector[pivot]), -1, prime) % prime
    return len(basis)


def tensor(x, y, z):
    return np.kron(np.kron(x, y), z)


def original_rows(X, Y, Z, own, a):
    aa, bb, cc = np.eye(a, dtype=np.int64), np.eye(len(Y[0]), dtype=np.int64), np.eye(len(Z[0]), dtype=np.int64)
    rows = [tensor(x, y, z) for y, z in zip(Y, Z) for x in aa]
    for i in range(own):
        rows.extend(tensor(X[i], y, Z[i]) for y in bb)
        rows.extend(tensor(X[i], Y[i], z) for z in cc)
    return rows


def main():
    data = json.loads(DATA.read_text())
    output_path = HERE / 'DONOR_CERTIFICATE_INDEPENDENT_CHECKS.json'
    new_only = '--new-only' in sys.argv
    checks = [c for c in json.loads(output_path.read_text())['checks'] if c['kind'] != 'anchor cross'] if new_only else []
    for entry in ([] if new_only else data['checks']):
        p = entry['prime']
        f = entry['actual_factors']
        X, Y, Z, u = [np.array(f[key], dtype=np.int64) for key in ['X', 'Y', 'Z', 'u']]
        rows = original_rows(X, Y, Z, 7, 3)
        first = rank(rows, p)
        rows += [tensor(u, Y[7], Z[8]), tensor(u, Y[8], Z[7])]
        second = rank(rows, p)
        assert (first, second) == (106, 108)
        checks.append({'prime': p, 'kind': 'tagged triple', 'ranks': [first, second]})
    for entry in ([] if new_only else data['donor_base_checks']):
        p = entry['prime']
        f = entry['actual_factors']
        X, Y, Z = [np.array(f[key], dtype=np.int64) for key in ['X', 'Y', 'Z']]
        assert np.array_equal(X[0], X[1])
        value = rank(original_rows(X, Y, Z, 5, 2), p)
        assert value == 72
        checks.append({'prime': p, 'kind': 'one-pair donor', 'rank': value})
    for entry in data.get('anchor_cross_checks', []):
        p = entry['prime']
        f = {key: np.array(value, dtype=np.int64) for key, value in entry['actual_factors'].items()}
        aa, bb = np.eye(3, dtype=np.int64), np.eye(6, dtype=np.int64)
        rows = []
        for i in range(7):
            rows.extend(tensor(f['X'][i], f['Y'][i], z) for z in bb)
            rows.extend(tensor(f['W'][i], y, f['Z'][i]) for y in bb)
        values = [rank(rows, p)]
        for i in range(8):
            rows.extend(tensor(x, f['U'][i], f['V'][i]) for x in aa)
            values.append(rank(rows, p))
        assert values == list(range(84, 109, 3))
        checks.append({'prime': p, 'kind': 'anchor cross', 'prefix_ranks': values})
    out = {'status': 'PASS', 'input_sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(), 'checks': checks}
    output_path.write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps(out))


if __name__ == '__main__':
    main()
