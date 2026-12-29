#!/usr/bin/env python3
"""Finite antichain-free coverage check for all k>=5, 7<=r<=14.

The leaves of 'literature_or_lemmas' are justified individually in the proof
document. A successful check proves arithmetic coverage, not those lemmas.
The integer Jacobian certificates are verified first.
"""
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
import runpy
import sys


LITERATURE_OR_LEMMAS = [
    ([2,2,2,2,7], 10, "basis", 0, 5, "max-axis rank5 in (2,2,2,7)"),
    ([2,2,2,3,4], 10, "basis", 0, 5, "AOP Theorem 4.12"),
    ([2,2,3,3,3], 12, "basis", 0, 6, "AOP Theorem 4.13"),
    ([2,2,2,2,6], 10, "basis", 0, 5, "max-axis rank5 in (2,2,2,6)"),
    ([2,2,2,2,2,3], 12, "basis", 0, 6, "minor 48 with s=7 includes six-point subrank"),
    ([2,2,2,2,2,2], 10, "CGG", 0, 0, "CGG Theorem 4.1"),
    ([2,2,2,3,5], 12, "basis", 0, 6, "AOP Theorem 4.13"),
    ([2,2,2,4,4], 12, "basis", 0, 6, "AOP Proposition 4.7"),
    ([2,2,2,2,11], 12, "near", 4, 0, "max-axis boundary theorem R+1"),
    ([2,3,3,3,3], 14, "basis", 0, 7, "AOP Corollary 5.5 (P²)^4"),
    ([2,2,2,2,2,4], 14, "basis", 0, 7, "mixed perfect at r=8"),
    ([2,2,2,2,3,3], 16, "basis", 0, 8, "exact (2,2,2,3,3) perfect at r=9"),
    ([2,2,2,3,7], 14, "basis", 4, 2, "coordinate disjoint radius-one 2 points"),
    ([2,2,2,2,12], 13, "near", 4, 0, "max-axis M−L"),
    ([2,2,2,2,13], 14, "near", 4, 0, "max-axis unbalanced boundary/balanced static rule"),
    ([2,2,2,2,4], 8, "Hamming", 0, 0, "mixed perfect"),
]


def tangent(dims):
    return 1 + sum(d - 1 for d in dims)


def compare(a, b):
    return len(a) == len(b) and all(x <= y for x,y in zip(a,b))


def check(certs, verify):
    anchors = []
    for cert in certs:
        d,s,rank,det = verify(cert)
        assert det != 0 and rank == min(prod(d), s*tangent(d))
        anchors.append((d,s))
    for d,s,kind,axis,t,source in LITERATURE_OR_LEMMAS:
        if kind == "basis":
            assert s == d[axis]*t
            y = d[:axis]+d[axis+1:]
            assert t*tangent(y) <= prod(y)
            # The cited Y-secant has rank t*tangent(y). Multiple-block lemma.
        elif kind == "near":
            y = d[:axis]+d[axis+1:]
            assert d[axis] <= s <= prod(y) and prod(y) - tangent(y) + 1 <= s
        elif kind == "CGG":
            assert all(x == 2 for x in d) and len(d) >= 5
        elif kind == "Hamming":
            assert d == [2,2,2,2,4] and s == 8
        else:
            assert False, kind
        anchors.append((d,s))
    for r in range(7,15):
        k = 5
        checked = 0
        while 2**k < r*(k+1):
            for d in combinations_with_replacement(range(2,r),k):
                n, d_tangent = prod(d), tangent(d)
                if r*d_tangent <= n:
                    assert any(s >= r and s*tangent(b) <= prod(b) and compare(b,d)
                               for b,s in anchors), ("sub", d, r)
                else:
                    assert any(s <= r and s*tangent(b) >= prod(b) and compare(d,b)
                               for b,s in anchors), ("super", d, r)
                checked += 1
            k += 1
        print("rank", r, "checked", checked, "sorted reduced formats; binary threshold", k)


if __name__ == "__main__":
    cert_source = (Path(sys.argv[1]) if len(sys.argv) > 1 else
                   Path(__file__).with_name("AOP-AllFactors-LowRank-Certificates.py"))
    ctx = runpy.run_path(str(cert_source))
    check(ctx["CERTIFICATES"], ctx["verify"])
