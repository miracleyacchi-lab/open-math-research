"""Finite integer checks for the large-target descendant forest, including copies."""
from collections import Counter
from decimal import Decimal, getcontext
from functools import cache
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "support-cuts-20261204"))
from verify_order_mass import KNOWN, factor


getcontext().prec = 60


@cache
def log_n(n):
    return Decimal(n).ln()


def moment_check(Q, wanted, targets, rows):
    L = log_n(Q)
    c = log_n(2*Q-1) - L

    def weight(q):
        x = log_n(q)
        return x + (x-L)*(x+L-c)/(2*c)

    received = sum(t*(weight(q) if t>1 else log_n(q)) for q,t in wanted.items())
    delivered = sum(m*weight(q) for p,row in rows.items() if p==2 or targets[p]>1
                    for q,m in row.items() if q>Q)
    # Decimal ln is rounded; the exact integer checks below have no tolerance.
    assert delivered + Decimal('1e-52') >= received


def envelope(root, cutoff):
    result = 1
    scale = 1
    while 1 + (root - 1) // scale > cutoff:
        result *= 1 + (root - 1) // scale
        scale *= 2
    return result


def check(n, cutoff):
    targets = factor(n)
    rows = {p: factor(p**e + 1) for p, e in targets.items()}
    assert Counter(factor(2*n)) == sum((Counter(row) for row in rows.values()), Counter())
    wanted = Counter({q: t for q, t in targets.items() if q > cutoff})
    high_part = {p: prod(q**v for q,v in row.items() if q > cutoff) for p,row in rows.items()}
    direct = prod(x for p,x in high_part.items() if p == 2 or targets[p]>1)
    terminal = prod(q**v for q,v in wanted.items() if v>1 or q<=2*cutoff-1)
    relays = [q for q,v in wanted.items() if v==1 and q>2*cutoff-1]
    assert direct*prod(high_part[q] for q in relays) == terminal*prod(relays)
    moment_check(cutoff, wanted, targets, rows)
    counted = Counter()
    row_bound = entry_bound = 1
    for p, row in rows.items():
        if p != 2 and targets[p] == 1:
            continue
        first = [q for q, copies in row.items() if q > cutoff for _ in range(copies)]
        seed = prod(first)
        row_bound *= envelope(seed, cutoff)
        entry_bound *= prod(envelope(q, cutoff) if targets[q] == 1 else q for q in first)
        front = first
        scale = 1
        loss = 0
        while front:
            value = prod(front)
            assert scale*(value-1) + loss == seed-1
            counted.update(front)
            next_front = [q for v in front if targets[v] == 1 for q, e in rows[v].items()
                          if q > cutoff for _ in range(e)]
            defect = value + 1 - 2*prod(next_front)
            assert defect >= 0
            if len(front) >= 2:
                assert defect > 0
            loss += scale*defect
            scale *= 2
            front = next_front
    assert counted == wanted
    value = prod(q**t for q,t in counted.items())
    assert value <= row_bound and value <= entry_bound
    return value, entry_bound, row_bound


if __name__ == "__main__":
    count = 0
    for n in KNOWN:
        factors = factor(n)
        assert prod(p**t+1 for p,t in factors.items()) == 2*n
        # Every cutoff in this range; bounds are identical for all larger cutoffs.
        for Q in range(2, max(factors) + 2):
            check(n, Q)
            count += 1
        print("n", n, "max exponent", max(factors.values()),
              "Q=7 exact, per-entry upper, per-row upper", check(n,7))
    print("exact integer cuts, frontier checks, and rounded moment comparisons", count)

