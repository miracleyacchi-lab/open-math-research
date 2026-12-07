"""Exact finite probe of root-at-one multiplicity in genuine prime trees.

This is not a search for H2 solutions or a finite exclusion of target exponents.
Eratosthenes gives exact small factorizations; every retained tree has complete
ordinary rows and pairwise disjoint child closures.
"""
from math import isqrt
from pathlib import Path
import json

LIMIT = 200_000
spf = list(range(LIMIT + 2))
for p in range(2, isqrt(LIMIT + 1) + 1):
    if spf[p] == p:
        for n in range(p * p, LIMIT + 2, p):
            if spf[n] == n:
                spf[n] = p

def factors(n):
    result = {}
    while n > 1:
        p = spf[n]
        result[p] = result.get(p, 0) + 1
        n //= p
    return result

def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out

def remove_one(a):
    assert sum(a) == 0 and len(a) > 1
    b = [0] * (len(a) - 1)
    b[-1] = a[-1]
    for i in range(len(b) - 1, 0, -1):
        b[i - 1] = a[i] + b[i]
    assert a[0] + b[0] == 0
    return b

records = {}
histogram = {}
examples = {}
unit_values = {}
for p in range(3, LIMIT + 1, 2):
    if p == 5 or spf[p] != p:
        continue
    row = factors(p + 1)
    h, w = row.pop(2, 0), row.pop(5, 0)
    assert h >= 1
    if any(k != 1 or q not in records for q, k in row.items()):
        continue
    labels = {p}
    polynomial = [1]
    valid = True
    for q in row:
        old = records[q]
        if labels.intersection(old['labels']):
            valid = False
            break
        labels.update(old['labels'])
        polynomial = multiply(polynomial, old['polynomial'])
    if not valid:
        continue
    polynomial = [0] * h + [5 ** w * x for x in polynomial]
    polynomial[0] -= 1
    assert polynomial[0] == -1
    assert sum(c * 2 ** i for i, c in enumerate(polynomial)) == p
    at_one = sum(polynomial)
    at_minus_one = sum(c * (-1) ** i for i, c in enumerate(polynomial))
    assert p == 3 or at_minus_one != 0
    core = polynomial[:]
    k = 0
    while sum(core) == 0:
        k += 1
        core = remove_one(core)
    record = {'root': p, 'h': h, 'w': w, 'children': list(row),
              'labels': labels, 'polynomial': polynomial,
              'at_one': at_one, 'at_minus_one': at_minus_one,
              'multiplicity_one': k, 'core': core}
    records[p] = record
    histogram[k] = histogram.get(k, 0) + 1
    examples.setdefault(k, []).append(p)
    if at_one in (-2, -1, 0, 1, 2):
        unit_values.setdefault(at_one, []).append(p)

def serialize(p):
    record = dict(records[p])
    record['labels'] = sorted(record['labels'])
    record['complete_rows'] = [
        {'p': q, 'factorization_p_plus_one': factors(q + 1)}
        for q in record['labels']]
    return record

output = {
    'status': 'PASS', 'scope': 'FINITE_GENUINE_TREE_SIGNATURE_PROBE_NOT_H2',
    'limit': LIMIT, 'valid_prime_trees': len(records),
    'multiplicity_histogram': histogram,
    'examples_by_multiplicity': {k: [serialize(p) for p in ps[:3]]
                                 for k, ps in examples.items()},
    'first_roots_by_value_at_one': {u: ps[:12] for u, ps in unit_values.items()},
    'new_H2_witnesses': 0, 'fresh_lean_runs': 0,
}
target = Path(__file__).with_suffix('.json')
target.write_text(json.dumps(output, indent=2) + '\n')
print(json.dumps({k: v for k, v in output.items()
                  if k not in ('examples_by_multiplicity',)}, indent=2))
