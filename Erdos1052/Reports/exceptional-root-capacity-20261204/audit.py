#!/usr/bin/env python3
"""Exact exclusion certificate for the unique binary root supplying 3.
No probable-prime result is used as a proof of primality: passing the
compositeness filters merely admits a candidate into the relaxed set.
"""
import argparse
import json
from math import isqrt

CASES = ((16, 27), (24, 33), (36, 43), (40, 44), (48, 48))

def smallprime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

SMALL = tuple(p for p in range(2, 1000) if smallprime(p))
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

def admissible(n):
    if n < 2 or n in (3, 5):
        return False
    for p in SMALL:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while not d & 1:
        d //= 2
        s += 1
    for a in BASES:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            # A strong Fermat witness excludes a prime, by the square-root
            # property in a field. Survivors need not be prime.
            return False
    return True

def options(B, T):
    return [(h, w, (1 << h) * 5**w - 1)
            for h in range(1, T) for w in range(B + 1)
            if (h + w) % 2 == 1
            and (w != 0 or (h >= 3 and smallprime(h)))
            and admissible((1 << h) * 5**w - 1)]

def log5(x, T):
    mod = 1 << T
    x %= mod
    if x % 4 == 3:
        x = (-x) % mod
    z = 0
    for i in range(T - 2):
        if pow(5, z, 1 << (i + 3)) != x % (1 << (i + 3)):
            z += 1 << i
    assert pow(5, z, mod) == x
    return z

def solve(B, T):
    n = 1 << (T - 2)
    target = (-log5(3, T)) % n
    # d -> minimum cost for this residual; w0 is the root's own charge.
    states = {(target - w0) % n: w0 for w0 in reversed(range(B + 1))}
    groups = {h: [] for h in range(2, T)}
    opts = options(B, T)
    for h, w, p in opts:
        g = max(2, h)
        l = log5(p, T)
        assert l % (1 << (g - 2)) == 0
        groups[g].append((l >> (g - 2), w))
    peak, sizes = len(states), []
    for g, items in groups.items():
        mod = 1 << (T - g)
        for l, w in items:
            # Copy on each distinct leaf: this is a 0/1, not an unbounded,
            # knapsack. Lower cost dominates at the same residue.
            new = states.copy()
            for d, cost in states.items():
                if cost + w <= B:
                    e = (d - l) % mod
                    if cost + w < new.get(e, B + 1):
                        new[e] = cost + w
            states = new
            peak = max(peak, len(states))
        # Higher groups cannot repair the low bit. Divide out the known bit.
        states = {d // 2: cost for d, cost in states.items() if d % 2 == 0}
        sizes.append(len(states))
        if not states:
            break
    return {"B": B, "T": T, "candidates": len(opts), "peak": peak,
            "layer_sizes": sizes, "terminal_group": g,
            "minimum_cost": states.get(0) if g == T - 1 else None,
            "excluded": not states}

def greedy_pure(B):
    """An additional relaxation with no charged direct leaves (w0<=B)."""
    maxh = maxsteps = 0
    witness = None
    for w0 in range(B + 1):
        for sign in (-1, 1):
            C = sign * 3 * 5**w0
            hs = []
            while True:
                d = abs(C - 1)
                assert d != 0
                h = (d & -d).bit_length() - 1
                if h < 3 or not smallprime(h):
                    if h > maxh:
                        maxh, witness = h, [w0, sign, hs.copy(), h]
                    maxsteps = max(maxsteps, len(hs))
                    break
                assert not hs or h > hs[-1]
                hs.append(h)
                # Refuse to claim a finite bound if a resource guard trips.
                if len(hs) > 100 or h > 10000:
                    raise RuntimeError("unresolved pure-leaf greedy branch")
                C *= 1 - (1 << h)
    return {"B": B, "pairs": 2 * (B + 1), "max_rejected_height": maxh,
            "max_selected_heights": maxsteps, "witness": witness,
            "excluded_modulus_exponent": maxh + 1}

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--small', action='store_true')
    args = p.parse_args()
    cases = CASES[:-1] if args.small else CASES
    rows = [solve(B, T) for B, T in cases]
    assert all(r['excluded'] for r in rows)
    assert solve(36, 40)['minimum_cost'] == 33  # surviving relaxed control
    pure = greedy_pure(16384)
    assert pure['max_rejected_height'] == 22
    print(json.dumps({"exclusions": rows, "nonempty_control": [36,40,33],
                      "pure_only": pure}, indent=2))

if __name__ == '__main__':
    main()
