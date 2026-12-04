"""Check the binary source identity and all truncation levels by integer arithmetic."""
from collections import Counter, defaultdict
from math import prod

from verify_joint_grid import data, factors, forest, row, test_certificates


def check_binary(a, reverse=False):
    source = 2**a + 1
    ordinary = forest(2, a)
    # Parent None is the source row. Every other edge strictly decreases.
    rows = {None: factors[source]}
    rows.update({p: factors[p + 1] for p in sorted(ordinary, reverse=reverse)})
    owners = set()
    children = defaultdict(list)
    extras = {}
    arrivals = Counter()
    for parent, fac in rows.items():
        extra = 1
        for p, v in fac.items():
            if p in (2, 5):
                continue
            arrivals[p] += v
            if p not in owners:
                owners.add(p)
                children[parent].append(p)
                v -= 1
            extra *= p**v
        extras[parent] = extra
    assert owners == set(ordinary)
    duplicate = prod(p**(v-1) for p, v in arrivals.items())
    assert duplicate == prod(extras.values())
    charges = [fac.get(5, 0) for fac in rows.values()]
    h = sum(fac.get(2, 0) for fac in rows.values())
    x = sum(charges)
    assert 2**h * 5**x * duplicate * prod(ordinary) == source * prod(p+1 for p in ordinary)
    checks = 0
    for level in sorted(set(charges) - {0}):
        values = {}
        for parent in [*sorted(ordinary), None]:
            fac = rows[parent]
            w = fac.get(5, 0)
            kept_power = 0 if w >= level else 5**w
            value = 2**fac.get(2, 0) * kept_power * extras[parent]
            value *= prod(values[c] for c in children[parent])
            values[parent] = value - (parent is not None)
        k = values[None]
        small = sum(w for w in charges if w < level)
        assert (k-source) % 5**level == 0
        assert abs(k) <= 2**(h+len(ordinary)) * duplicate * 5**small
        checks += 1
    return h, x, len(ordinary), sum(v-1 for v in arrivals.values()), checks


if __name__ == '__main__':
    test_certificates()
    known = (6, 60, 90, 87360, 146361946186458562560000)
    exponents = [(n & -n).bit_length() - 1 for n in known]
    all_inputs = sorted(set(data['binary']) | set(exponents) | {1122})
    outputs = {}
    for a in all_inputs:
        summary = check_binary(a)
        assert check_binary(a, reverse=True) == summary
        outputs[a] = summary
    assert row(1122,43)[4:] == (320,57)
    for n, a in zip(known, exponents):
        print('known', n, 'a H X |U2| excess levels', a, *outputs[a])
    print('1122,43: binary H X |U2| excess levels', *outputs[1122], 'joint B2 B5', 320, 57)
    print('grid binary inputs', len(data['binary']), 'unique incl controls', len(all_inputs),
          'charge-level tests across both owner orders', 2*sum(r[-1] for r in outputs.values()))
