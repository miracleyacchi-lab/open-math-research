#!/usr/bin/env python3
"""Accounting only. Tangent proofs come from the Lean Batch certificates."""
import csv
from pathlib import Path

root = Path(__file__).resolve().parent

def rank(a,b,c):
    den = a+b+c-2
    return (a*b*c+den-1)//den

def witness_counts(filename):
    data = set()
    cells = set()
    for row in csv.DictReader(filename.open(), delimiter="\t"):
        a,b,t,n = map(int, (row["a"], row["b"], row["cTop"], row["count-in-smallUpper34"]))
        L = a+b-2
        r = rank(a,b,t)
        assert 13 <= a <= 24 and a <= b <= 34 and b < t < (a-1)*(b-1)
        assert 2*L <= t+5 and 3*b < a*b-r
        assert (a,b,t) not in data
        assert t == min((a-1)*(b-1)-1, r*L//(a*b-r))
        data.add((a,b,t))
        low=max(b+1,2*L-5)
        segment={(a,b,c) for c in range(low,t+1) if rank(a,b,c)==r}
        assert len(segment)==n and not (segment & cells)
        cells |= segment
    return data,cells

a,b=witness_counts(root/"Upper34First"/"CENSUS.tsv")
c,d=witness_counts(root/"Upper34Second"/"CENSUS.tsv")
assert not (a&c) and not (b&d)
print(len(a),len(b),len(c),len(d),len(a|c),len(b|d))
e,f=witness_counts(root/"Upper34Third"/"CENSUS.tsv")
assert not ((a|c)&e) and not ((b|d)&f)
print(len(e),len(f),len(a|c|e),len(b|d|f))
