"""Exact finite controls for WIDTH.md and ARBITRARY_DEPTH_GAP.md."""

from collections import Counter, defaultdict
from functools import cache
from math import prod

from verify_ancestor_bounds import factor, val


def ordinary(factors, blocked):
    return [(p, exponent) for p, exponent in factors.items() if p not in blocked]


def add_to_product(left, right):
    product = defaultdict(int)
    for i, a in left.items():
        for j, b in right.items():
            product[i + j] += a * b
    return product


def expansion(children, constant, weight):
    coefficients = {weight: constant}
    for child in children:
        coefficients = add_to_product(coefficients, child)
    coefficients[0] = coefficients.get(0, 0) - 1
    return {i: a for i, a in coefficients.items() if a}


def width_controls(e, base=5, foreign=()):
    root = base**e + 1
    blocked = {2, base, *foreign}
    parents = defaultdict(list)
    pending = [0]
    seen = set()
    while pending:
        p = pending.pop()
        if p in seen:
            continue
        seen.add(p)
        for q, count in ordinary(factor(p + 1 if p else root), blocked):
            parents[q].extend([p] * count)
            pending.append(q)

    positive = {p for p in parents if (p + 1) % base == 0}
    deficit = e - sum(val(p + 1, base) for p in positive)
    for select in (min, max):
        chosen = {p: select(sources) for p, sources in parents.items()}
        frozen_products = {p: 1 for p in seen}
        children = defaultdict(list)
        for p, sources in parents.items():
            children[chosen[p]].append(p)
            counts = Counter(sources)
            counts[chosen[p]] -= 1
            for source, count in counts.items():
                frozen_products[source] *= p**count

        @cache
        def polynomial(p):
            block = p + 1 if p else root
            constant = frozen_products[p] * 2**val(block, 2)
            constant *= prod(q**val(block, q) for q in foreign)
            weight = val(block, base)
            return expansion((polynomial(q) for q in children[p]), constant, weight)

        coefs = polynomial(0)
        assert sum(c * base**s for s, c in coefs.items()) == base**e
        assert coefs[0] % 2 and all(c % 2 == 0 for s, c in coefs.items() if s)
        length = sum(abs(c) for c in coefs.values())
        assert length <= base**(3 * deficit + 1)
        exponents = sorted(coefs) + [e]
        assert all(base**(y - x) <= length for x, y in zip(exponents, exponents[1:]))
        has_charged_descendant = set()
        for q in positive:
            v = chosen[q]
            while v:
                has_charged_descendant.add(v)
                v = chosen[v]
        width = len(positive - has_charged_descendant)
        r = len(positive)
        if width:
            assert len(coefs) * width**width <= (width + r)**width
            assert e * width**width <= (3 * deficit + 1) * (width + r)**width
        else:
            assert e == deficit


def gap_controls(base, t):
    source = base**t + 1
    blocked = {2, 5} if base in (2, 5) else {2, base}
    count = 0
    eligible = 0
    top = factor(source)
    def walk(path, entries, cofactor, intercept):
        nonlocal count, eligible
        count += 1
        p = path[-1]
        endpoint = factor(p + 1)
        u = endpoint.get(base, 0)
        if (base != 2 and base**u >= 5) or (base == 2 and t >= 7 and u >= 3):
            eligible += 1
            n, d, x = t - u, t - 2 * u, base**u
            Q, A = base**d, (p + 1) // x
            B, remainder = divmod(cofactor + intercept + 1, x)
            assert remainder == 0 and A * cofactor == base**n + B
            M, K = source // path[0], 0
            assert (Q + B**2) % M == 0
            for parent, child in zip(path, path[1:]):
                c = (parent + 1) // child
                M, K = c * M, K + M
                assert (Q * (K + 1) + B**2) % M == 0
                if M > 2 * B**2:
                    assert c <= 4 * Q
            assert (M, K) == (cofactor, intercept)
            assert M <= max(2 * B**2, 2 * Q) * (4 * Q)**(len(path) - 1)
            assert base**n <= 32 * 4**(len(path) - 1) * Q**(len(path) + 1)
            if len(path) == 1:
                assert 3 * u + 1 <= t
            assert val(B, base) == sum(val(v + 1, base) for v in path[:-1])
            assert 2 * u + val(B, base) <= t + (base == 2)
            parts = entries + Counter(endpoint)
            parts[base] -= u
            assert prod(l**v for l, v in parts.items()) == A * M
            assert prod(l**v for l, v in parts.items() if l > 4 * Q) <= 2 * B**2
            if base == 2:
                assert len(path) - 1 <= d + 1 and n <= d**2 + 7*d + 11
            else:
                assert len(path) - 1 <= val(base**n + B, 2)
                assert (B + base**n) % 4 == 0

        for child, _ in ordinary(endpoint, blocked):
            branch = Counter(endpoint)
            branch[child] -= 1
            walk(path + (child,), entries + branch,
                 cofactor * ((p + 1) // child), intercept + cofactor)

    for p, _ in ordinary(top, blocked):
        entries = Counter(top)
        entries[p] -= 1
        walk((p,), entries, source // p, 0)
    return count, eligible


if __name__ == '__main__':
    for e in [*range(1, 21), 43]:
        width_controls(e)
    print('Five forest widths and coefficient gaps: 21 sources, two markings each')
    for q, exponents in ((2, [*range(1, 33), 1122]), (5, [*range(1, 21), 43])):
        rows = [gap_controls(q, t) for t in exponents]
        print('base', q, 'sources', len(rows), 'paths', sum(t[0] for t in rows),
              'eligible', sum(t[1] for t in rows))
    for q in [3, 7, 11, 13]:
        rows = []
        for t in range(1, 7):
            width_controls(t, base=q)
            width_controls(t, base=q, foreign=(5,))
            rows.append(gap_controls(q, t))
        print('general odd hub', q, 'width forests', 24, 'paths', sum(r[0] for r in rows),
              'eligible', sum(r[1] for r in rows))
    known = [{2:1,3:1}, {2:2,3:1,5:1}, {2:1,3:2,5:1},
             {2:6,3:1,5:1,7:1,13:1},
             {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]
    for f in known:
        n = prod(p**u for p, u in f.items())
        assert prod(p**u + 1 for p, u in f.items()) == 2 * n
        for q in f.keys() & {2, 5}:
            gap_controls(q, f[q])
        if 5 in f:
            width_controls(f[5])
        print('known', n, 'passed')
