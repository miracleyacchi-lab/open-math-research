"""Independent replay of two *saved* actual finite certificates.

No configuration generation, search, NumPy, source-verifier import, or retries.
Only the saved full-minor generator indices at the prime 1009 are replayed.
"""
from pathlib import Path
from hashlib import sha256
import json

BASE = Path(__file__).resolve().parent.parent


def unit(n, j):
    return [int(i == j) for i in range(n)]


def product_column(x, y, z):
    # Tensor coordinate index ((i*b)+j)*c+k.
    return [x[i] * y[j] * z[k]
            for i in range(len(x))
            for j in range(len(y))
            for k in range(len(z))]


def actual_generators(config):
    a, b, c = config['dimensions']
    columns = []
    for p in config['own']:
        x, y, z = p['A'], p['B'], p['C']
        columns.extend(product_column(unit(a, i), y, z) for i in range(a))
        columns.extend(product_column(x, unit(b, j), z) for j in range(b))
        columns.extend(product_column(x, y, unit(c, k)) for k in range(c))
    for p in config['C_only_pairs']:
        columns.extend(product_column(p['A'], p['B'], unit(c, k))
                       for k in range(c))
    for p in config['A_only_probes']:
        columns.extend(product_column(unit(a, i), p['B'], p['C'])
                       for i in range(a))
    return columns


def determinant_mod_p(rows, prime):
    # Independent ordinary scalar row elimination; no pivot normalization.
    a = [[x % prime for x in row] for row in rows]
    n = len(a)
    assert all(len(row) == n for row in a)
    det = 1
    for j in range(n):
        pivot_row = next((i for i in range(j, n) if a[i][j]), None)
        if pivot_row is None:
            return 0
        if pivot_row != j:
            a[j], a[pivot_row] = a[pivot_row], a[j]
            det = -det
        pivot = a[j][j]
        det = det * pivot % prime
        inverse = pow(pivot, -1, prime)
        for i in range(j + 1, n):
            multiplier = a[i][j] * inverse % prime
            if multiplier:
                for k in range(j + 1, n):
                    a[i][k] = (a[i][k] - multiplier * a[j][k]) % prime
            a[i][j] = 0
    return det % prime


def main():
    records = []
    for case in ['residue1_three_packets', 'residue2_three_packets']:
        source = BASE / 'residue_pooling_continuation/results' / f'{case}_mod_1009.json'
        raw = source.read_bytes()
        data = json.loads(raw)
        config = data['configuration']
        a, b, c = config['dimensions']
        assert (a, c) == (3, 6)
        assert len(config['own']) == 9
        for j, p in enumerate(config['own']):
            packet, local = divmod(j, 3)
            e0, e1 = unit(6, 2*packet), unit(6, 2*packet+1)
            expected = [e0, e1, [x+y for x, y in zip(e0, e1)]][local]
            assert p['C'] == expected
        columns = actual_generators(config)
        last = data['prefixes'][-1]
        indices = last['generator_indices']
        assert len(indices) == len(set(indices)) == a*b*c
        assert all(0 <= i < len(columns) for i in indices)
        # Same rows-as-generators convention as the saved determinant;
        # transpose has the same determinant, so this is the actual column minor.
        selected = [columns[i] for i in indices]
        det = determinant_mod_p(selected, data['prime'])
        assert det == last['full_minor_determinant_mod_prime'] != 0
        canonical = json.dumps(columns, sort_keys=True, separators=(',', ':')).encode()
        assert sha256(canonical).hexdigest() == last['integer_vectors_sha256']
        records.append({'source':str(source), 'source_sha256':sha256(raw).hexdigest(),
                        'dimensions':[a,b,c], 'minor_order':a*b*c, 'prime':data['prime'],
                        'independently_recomputed_determinant':det,
                        'generator_digest_matches':True,
                        'fixed_C2_packet_patterns_match':True})
    report = {'status':'PASS', 'scope':'Independent replay of two fixed saved minors only; no parameter scan or general theorem inferred from samples.', 'records':records}
    target = Path(__file__).with_name('INDEPENDENT_POOLING_MINOR_CHECK.json')
    target.write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n')
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
