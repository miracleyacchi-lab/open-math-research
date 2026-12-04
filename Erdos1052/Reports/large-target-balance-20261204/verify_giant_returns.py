"""Exact band-return and largest-payment checks on the five unitary perfect numbers."""
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "support-cuts-20261204"))
from verify_order_mass import KNOWN, factor


def check(n):
    exps = factor(n)
    assert prod(b**t+1 for b,t in exps.items()) == 2*n
    all_singletons = {p for p,t in exps.items() if p != 2 and t == 1}
    used = set()
    payments = {}
    owned = {}
    rows = {p: factor(p**t + 1) for p,t in exps.items()}
    individual = 0
    for b, t in exps.items():
        if b!=2 and t==1:
            continue
        pending = [p for p in factor(b**t+1) if p in all_singletons]
        entries = []
        owned[b] = set()
        while pending:
            v = pending.pop()
            assert v not in used
            used.add(v)
            owned[b].add(v)
            row = factor(v+1)
            if b in row:
                entries.append((v,row[b]))
            pending.extend(p for p in row if p in all_singletons)
        payments[b] = entries
        sizes = sorted([w for _,w in entries],reverse=True)
        for j in range(1,len(sizes)+1):
            assert b**(sum(sizes[:j])+sizes[j-1]) <= 64*j*b**t
            individual += 1
    assert used == all_singletons
    def external_cut(group):
        incoming = prod(q**v for p,row in rows.items() if p not in group
                        for q,v in row.items() if q in group)
        outgoing = prod(q**v for p in group for q,v in rows[p].items() if q not in group)
        abundance = prod(Fraction(p**exps[p]+1, p**exps[p]) for p in group)
        assert abundance == Fraction((2 if 2 in group else 1)*outgoing, incoming)
        assert Fraction(1, incoming) <= abundance-1 <= 2*sum(Fraction(1,p**exps[p]) for p in group)
        return incoming

    cnt = 0
    mutual = 0
    for T in range(1,max(exps.values())+1):
        primary = [b for b in payments if exps[b] >= T]
        for Q in sorted({3,max(exps)+1} | {v+off for v in used for off in (-1,0,1) if v+off>2}):
            left = Fraction(0)
            for b in primary:
                selected = [(v,w) for v,w in payments[b] if v>Q]
                val = Fraction(b**sum(w for v,w in selected),b**exps[b])
                if selected:
                    assert val <= 32*sum(Fraction(1,v-1) for v,w in selected)
                left += val
            assert left <= Fraction(32*(exps[2]+1),Q-1) + Fraction(len(primary),2**T)
            combined = {p for p,t in exps.items() if t>=T or p>Q}
            assert Fraction(1,external_cut(combined)) <= 2*(
                Fraction(sum(t>=T for t in exps.values()),2**T) + Fraction(exps[2]+2,Q))
            for size in range(1,len(primary)+1):
                for hubs in combinations(primary,size):
                    giant_owned = {p for b in hubs for p in owned[b] if p>Q}
                    vertices = set(hubs) | giant_owned
                    assert not any(q in giant_owned for p,row in rows.items() if p not in vertices for q in row)
                    assert Fraction(1,external_cut(vertices)) <= 2*(Fraction(size,2**T)+Fraction(len(giant_owned),Q))
                    mutual += 1
            cnt += 1
    return cnt, individual, mutual


if __name__ == "__main__":
    for n in KNOWN:
        print(n,"band comparisons, positive payment cuts, mutual cluster cuts",check(n))

