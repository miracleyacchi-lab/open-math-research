#!/usr/bin/env python3
"""Independent trial-division verification of the published numerical tables.

Reads table parameters and expected outputs, but imports no primary code.
This checks the concrete alphabets, not Matveev's theorem or H2.
"""
from fractions import Fraction
from pathlib import Path
import hashlib
import json
from math import isqrt


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n)+1, 2))


def minimum_height(delta, target):
    v = 0
    while delta * (1 << v) < target:
        v += 1
    return v


def main():
    here = Path(__file__).resolve().parent
    rows = json.loads((here/'audit-result.json').read_text())['tables']
    checked = []
    for row in rows:
        a0, B = row['a0'], row['relative_budget_B']
        n = (1 << a0) + 1
        gaps = []
        for w in range(B+1):
            p2 = 1
            while 2*p2 <= n:
                p2 *= 2
            gaps.append(Fraction(n-p2, p2))
            n *= 5
        delta = min(gaps)
        A = minimum_height(delta, 4)
        m = minimum_height(delta, 8*(B+2))
        assert str(delta) == row['delta']
        assert A == row['a_threshold_A'] and m == row['leaf_height_m']
        M = 1 << m
        labels = []
        five = 1
        for w in range(B+1):
            value = 2*five
            while value <= M:
                p = value-1
                if p not in (2, 5) and prime(p):
                    labels.append(p)
                value *= 2
            five *= 5
        assert len(set(labels)) == len(labels) == row['exact_palette_count']
        assert len(labels) <= m*m//4 == row['coarse_packing_bound']
        checked.append({'a0': a0, 'B': B, 'A': A, 'm': m,
                        'delta': str(delta), 'leaves': sorted(labels)})
    count = 0
    for m in range(2, 101):
        pairs = [(h,w) for h in range(1,m) for w in range(1,m)
                 if h+2*w <= m-1]
        assert len(pairs) == (m-2)**2//4
        assert m-1+len(pairs) == m*m//4
        count += 1
    out = {'status':'PASS', 'table_rows':len(checked), 'grid_identities':count,
           'method':'independent integer arithmetic and exhaustive trial division',
           'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           'tables':checked}
    (here/'table_check.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':'PASS','table_rows':len(checked),'grid_identities':count}))


if __name__ == '__main__':
    main()
