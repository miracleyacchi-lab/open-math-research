"""Finite regression only; not used in the universal proof."""
from itertools import combinations
from math import gcd, prod


def strip(n, support):
    for q in support:
        while n % q == 0:
            n //= q
    return n


def forward(D, support):
    Q = prod(support)
    states = {u for u in range(1, D + 1) if gcd(u, Q) == 1}
    multipliers = [k for k in range(2, 2 * D + 1) if strip(k, support) == 1]
    return {(u, k*u-D, k) for u in states for k in multipliers if k*u-D in states}


def reverse(D, support):
    edges = set()
    Q = prod(support)
    for v in range(1, D + 1):
        if any(v % q == 0 for q in support):
            continue
        u = D + v
        while (g := gcd(u, Q)) > 1:
            u //= g
        k = (D + v) // u
        if 1 <= u <= D and k >= 2:
            edges.add((u, v, k))
    return edges


def check_cycles(edges, support):
    pred = {v: (u, k) for u, v, k in edges}
    assert len(pred) == len(edges)
    done, cycles = set(), 0
    for v in pred:
        pos, path = {}, []
        while v in pred and v not in done and v not in pos:
            pos[v] = len(path)
            path.append(v)
            v = pred[v][0]
        if v in pos:
            cycle = path[pos[v]:]
            word = [pred[w][1] for w in reversed(cycle)]
            K, c = 1, 0
            for k in word:
                K, c = k*K, k*c+1
            modulus = next(p for p in (11, 13, 17) if p not in support)
            assert gcd(K, modulus) == 1
            residue = 0
            for _ in range(modulus):
                residue = (K*residue-c) % modulus
                if residue == 0:
                    break
            assert residue == 0
            cycles += 1
        done.update(path)
    return cycles


def main():
    supports = [s for k in range(1, 5) for s in combinations((2, 3, 5, 7), k)]
    cases = edges = cycles = 0
    for D in range(1, 129):
        for S in supports:
            if gcd(D, prod(S)) != 1:
                continue
            f, b = forward(D, S), reverse(D, S)
            assert f == b
            cases += 1
            edges += len(f)
            cycles += check_cycles(f, S)
    print(f'cases={cases} edges={edges} cycles={cycles} PASS')


if __name__ == '__main__':
    main()
