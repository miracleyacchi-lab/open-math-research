"""Exact source-induced ray search with the five-anchor reductions."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod
from verify_five_anchor_gap import optimize
from verify_four_anchor_gap import prime as slow_prime, target

prime = cache(slow_prime)


@cache
def full_ray(b):
    ray = []
    while prime(b):
        ray.append(b)
        b = 2 * b - 1
    return tuple(ray)


def factor(n):
    factors = []
    d = 3
    while d * d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 2
    if n > 1:
        factors.append(n)
    return factors


def root_options(p):
    roots = []
    while p > 2 and prime(p):
        roots.append(p)
        p = (p + 1) // 2
    return roots


def prefixes(b, needed):
    path = full_ray(b)
    for i in range(1, len(path) + 1):
        block = path[:i]
        if needed.issubset(block) and all(v % 3 != 2 for v in block[1:]):
            yield block


def patterns(a):
    fs = factor(2**a + 1)
    if any(fs.count(p) > 1 for p in [3, 5, 7]):
        return
    for short in [(7,), (7, 13)]:
        core = {3, 5, *short}
        active = sorted(set(fs) - core)
        rootsets = {tuple(sorted(set(opts))) for opts in product(*(root_options(p) for p in active))}
        for roots in sorted(rootsets):
            if set(roots) & core or len(roots) > 3:
                continue
            for extras in product(*(prefixes(b, set()) for b in roots)):
                paths = ((3,5), short) + extras
                flat = tuple(v for path in paths for v in path)
                if len(flat) != len(set(flat)) or not set(fs).issubset(flat):
                    continue
                if any(fs.count(p)>1 for path in paths for p in path[1:]):
                    continue
                yield paths


def geometry_base(paths):
    return Q(8,5)*Q(8,7)*prod(
        (Q(2**(len(run)-1)*run[0],run[-1]) for run in paths[1:]), start=Q(1))


def add_by_bound(paths, a):
    T = target(a)
    base = geometry_base(paths)
    if base >= T:
        return 0
    roots = tuple(run[0] for run in paths[2:])
    best, _ = optimize(base, roots, T, 0, None)
    assert best < T
    # x < 1 + 2G/(T-G), G <= best, a rational strict inequality.
    return ((T+best)/(T-best)).__ceil__()-1



def complete_geometries(a):
    seen = set()
    max_cap = 0
    partial = set(patterns(a))
    for paths in partial:
        if len(paths) == 5:
            seen.add(paths)
            continue
        assert len(paths) == 4 or a == 16
        if a == 16:
            continue
        cap = add_by_bound(paths, a)
        max_cap = max(cap, max_cap)
        used = {v for path in paths for v in path}
        for b in range(11, cap + 1, 2):
            if b in used or not prime(b):
                continue
            for extension in prefixes(b, set()):
                if used.isdisjoint(extension):
                    seen.add(paths[:2] + tuple(sorted((*paths[2:], extension))))
    return len(partial), max_cap, seen


def v2(n):
    return (n & -n).bit_length() - 1


def admissible_parities(a, paths):
    # 3,5 contribute three dyadic units together. The 7 anchor
    # contributes three. All other regular extensions contribute one.
    extensions = sum(len(path)-1 for path in paths[1:])
    bases = tuple(path[0] for path in paths[2:])
    for odd in product((False, True), repeat=3):
        if any(yes and p % 3 == 2 for p,yes in zip(bases, odd)):
            continue
        if 6 + extensions + sum(v2(p+1) if yes else 1 for p,yes in zip(bases, odd)) != a+1:
            continue
        yield odd


def main():
    assert Q(1) + Q(1,65537**2) < Q(2148787888,2148787886)
    print('a   partial  last-cap  completed  large-label  parities')
    for a in range(12,55,2):
        count, cap, full = complete_geometries(a)
        large = sorted(paths for paths in full if max(max(ray) for ray in paths)>20000)
        rows = [(paths,odd) for paths in large for odd in admissible_parities(a,paths)]
        print(a,count,cap,len(full),len(large),len(rows),flush=True)
        assert not rows


if __name__ == '__main__':
    main()
