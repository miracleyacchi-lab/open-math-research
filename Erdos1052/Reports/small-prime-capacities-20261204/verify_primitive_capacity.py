"""Exhaust every subset of admissible odd-source order packets for the five known controls."""
from itertools import combinations
from verify_local_capacity_limit import factor


def main(n):
    f = dict(factor(n))
    odd = f.keys() - {2}
    lifted = {q: sum(factor(t)[q] for p, t in f.items() if pow(p, t, q) == q-1) for q in odd}
    packets = []
    roots = {}
    for p in odd:
        for b in range(1, f[p]+1):
            if f[p] % b or f[p]//b % 2 == 0 or (b == 1 and not (set(factor(p+1)) - {2})):
                continue
            pair = (p,b)
            roots[pair] = [q for q in odd if pow(p, b, q) == q-1 and
                           all(pow(p, 2*b//d, q) != 1 for d in factor(2*b))]
            assert roots[pair]
            packets.append(pair)
    patterns = 0
    for size in range(len(packets)+1):
        for sample in combinations(packets,size):
            coarse = sum(min(f[q]-lifted[q], len({p for p,b in sample if (q-1)%(2*b)==0})) for q in odd)
            fine = sum(min(f[q]-lifted[q], len({p for p,b in sample if q in roots[p,b]})) for q in odd)
            assert coarse >= fine >= size
            patterns += 1
    print(n, 'packets', len(packets), 'all subsets', patterns, 'both capacity cuts passed')


if __name__ == '__main__':
    for n in (6,60,90,87360,146361946186458562560000):
        main(n)
