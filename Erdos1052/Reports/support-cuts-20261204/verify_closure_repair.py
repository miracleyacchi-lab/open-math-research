"""Exact fixed-exponent support completions and dyadic repairs; Python standard library."""
import json
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
for directory in ('joint-budgets-20261204', 'small-prime-capacities-20261204'):
    sys.path.insert(0, str(HERE.parent / directory))
import verify_joint_grid as grid
import verify_near_capacity as near

certificate = json.loads((HERE / 'closure_factors.json').read_text())
for mapping, key in ((grid.pocklington, 'P'), (grid.elliptic, 'E')):
    for label, record in certificate[key].items():
        p = int(label)
        assert p not in mapping or mapping[p] == record
        mapping[p] = record

@cache
def prime(p):
    if str(p) in near.DATA['pratt']:
        return near.prime(p)
    return grid.prime(p)

factors = dict(grid.factors)
def register(n, row):
    f = {int(p): int(v) for p, v in row.items()}
    assert n not in factors or factors[n] == f
    factors[n] = f

for _, successors in near.DATA['roots'].values():
    for p, row in successors.items():
        register(int(p)+1, row)
for n, row in certificate['factor'].items():
    register(int(n), row)

@cache
def factor(n):
    f = factors[n] if n in factors else near.trial(n)
    assert n in factors or n < 10**6
    assert prod(p**v for p,v in f.items()) == n
    assert all(v > 0 and prime(p) for p,v in f.items())
    return f


def ratio(a, odd):
    return Fraction((2**a + 1) * prod(p**v + 1 for p,v in odd.items()),
                    2**a * prod(p**v for p,v in odd.items()))


def complete(a, initial):
    odd = dict(initial)
    root = factor(2**a + 1)
    pending = set(odd) | set(root)
    for p in pending:
        odd.setdefault(p, 1)
    done = set()
    supply = Counter(root)
    while pending:
        p = pending.pop()
        done.add(p)
        row = factor(p**odd[p] + 1)
        supply.update(row)
        for q in row.keys() - {2} - done:
            odd.setdefault(q, 1)
            pending.add(q)
    assert set(odd) == done
    assert supply.keys() <= set(odd) | {2}
    initial_outputs = set(root)
    for p,v in initial.items():
        initial_outputs.update(factor(p**v+1).keys() - {2})
    assert max(odd) == max(set(initial) | initial_outputs)
    return odd, supply


def anchors(odd):
    # The exact factorization of (p+1)/2 decides whether it is an odd prime.
    def is_anchor(p,v):
        if v > 1:
            return True
        f = factor(p+1)
        return f[2] != 1 or sum(f.values()) != 2
    return sum(is_anchor(p,v) for p,v in odd.items())


def primitive(a):
    d = 2*a
    return [p for p in sorted(factor(2**a+1))
            if pow(2,d,p) == 1 and all(pow(2,d//q,p) != 1 for q in factor(d))]


def digits(x, places=12):
    return str(x.numerator * 10**places // x.denominator)


def run():
    for n in near.KNOWN:
        f = near.trial(n)
        a = f.pop(2)
        out, incoming = complete(a, f)
        assert out == f and incoming[2] == a+1
        assert all(incoming[p] == v for p,v in out.items())
        assert ratio(a, f) == 2
        print('known stable', n, 'anchors', anchors(f))

    for p in certificate['P'].keys() | certificate['E'].keys():
        assert grid.prime(int(p))
    for j, (vals, successors) in near.DATA['roots'].items():
        j = int(j)
        a = 6+2*j
        near.verify_witness(j, vals, successors)
        old = near.BASE | {p:1 for p in vals}
        original_m = anchors(old)
        print('start', original_m, 'a', a, 'P', max(old))
        for stage in (1,2):
            F0 = ratio(a, old)
            odd, supply = complete(a, old)
            new_a = supply[2]-1
            F = ratio(a, odd)
            G = ratio(new_a, odd)
            P = max(odd)
            excess = sum(max(0,supply[p]-v) for p,v in odd.items())
            missing = sum(supply[p] == 0 for p in odd)
            ordinary_overload = max((sum(factor(q**t+1).get(p,0) for q,t in odd.items())-v,p)
                                    for p,v in odd.items())
            assert ordinary_overload[0] > 0
            if stage==1:
                assert P == max(old) and F > 2 and G > 2
            else:
                x = 2**a
                assert G/F0 >= 1+Fraction(x,2*(x+1)**2)
            print('wave',stage,'a',a,'odd',len(odd),'anchors',anchors(odd),'P',P,
                  'floor(10^12*A)',digits(F),'new_a',new_a,
                  'floor(10^12*A_reset)',digits(G),'sum_odd_excess',excess,
                  'missing_singletons',missing,'max_odd_only_overrun',ordinary_overload,
                  'primitive_binary', primitive(a))
            a, old = new_a, odd
    print('CLOSURE_REPAIR_PASS')

if __name__ == '__main__':
    run()
