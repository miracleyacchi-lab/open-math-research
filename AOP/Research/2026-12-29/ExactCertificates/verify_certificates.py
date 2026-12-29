#!/usr/bin/env python3
"""Exact replay for AOP tangent minors, standard library only.

python3 verify_certificates.py certificates.json
A lower_only record proves lower rank only: see PROOFS.md for any upper bound.
The checker reconstructs literal tangent entries and computes the integer
minor determinant by fraction-free elimination, never trusting a rank oracle.
"""
import json
import math
import sys
from itertools import product

def require(b, why):
    if not b:
        raise ValueError(why)

def vector(v, n):
    return isinstance(v, list) and len(v) == n and all(type(x) is int for x in v) and any(v)

def matrix(d, full, arms):
    k = len(d)
    require(k > 0 and all(type(x) is int and x > 0 for x in d), "invalid dimensions")
    require(len(arms) == k, "invalid arm list")
    cols = []
    for point in full:
        require(len(point) == k and all(vector(v,n) for v,n in zip(point,d)), "invalid full point")
        cols.extend((point,i,a) for i in range(k) for a in range(d[i]))
    for i, group in enumerate(arms):
        for labels in group:
            require(len(labels) == k and labels[i] is None, "invalid arm label")
            require(all(vector(labels[j],d[j]) for j in range(k) if j != i), "invalid arm factors")
            cols.extend((labels,i,a) for a in range(d[i]))
    return [
        [math.prod(labels[j][r[j]] for j in range(k) if j != i) if r[i] == a else 0
         for labels,i,a in cols]
        for r in product(*(range(n) for n in d))
    ]

def bareiss(A):
    """Determinant over Z; check every exact division."""
    n = len(A)
    if n == 0:
        return 1
    B = [list(row) for row in A]
    sign, prev = 1, 1
    for k in range(n-1):
        p = next((i for i in range(k,n) if B[i][k]), None)
        if p is None:
            return 0
        if p != k:
            B[p],B[k] = B[k],B[p]
            sign = -sign
        pivot = B[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                q, r = divmod(B[i][j]*pivot - B[i][k]*B[k][j], prev)
                require(r == 0, "Bareiss division not exact")
                B[i][j] = q
            B[i][k] = 0
        prev = pivot
    return sign*B[-1][-1]

def index_list(xs, n):
    return all(type(i) is int and 0 <= i < n for i in xs) and len(set(xs)) == len(xs)

def first_split(d, s):
    """Unmarked state only: check every axis, width, and integer owner split."""
    n = math.prod(d)
    delta = 1 + sum(x-1 for x in d)
    room = n - s*delta
    lo,hi = sorted((0,room))
    for i, a in enumerate(d):
        for width in range(1, a):
            for t in range(s+1):
                first_room = width*(n//a-s)-t*(delta-a)
                if lo <= first_room <= hi:
                    return i,width,t
    return None

def verify(c):
    d,full,arms = c["dimension"],c["full"],c["arms"]
    A = matrix(d,full,arms)
    rows,cols = c["minor"]["rows"],c["minor"]["columns"]
    t = len(rows)
    expect = min(math.prod(d), len(full)*(1+sum(n-1 for n in d))+sum(n*len(a) for n,a in zip(d,arms)))
    require(c["claim"] in ("expected","lower_only"), "unknown claim")
    require(len(cols) == t <= expect and index_list(rows,len(A)) and index_list(cols,len(A[0])), "invalid minor")
    if c["claim"] == "expected":
        require(t == expect, "minor has wrong size for expected rank")
    det = bareiss([[A[i][j] for j in cols] for i in rows])
    p = c["modulus"]
    require(type(p) is int and p > 1 and det % p != 0, "invalid modulus or zero nominated residue")
    if c["no_first_split"]:
        require(not any(arms) and first_split(d,len(full)) is None, "claimed split obstruction is false")
    if "bridge_base" in c:
        require(d == [2]*5 and not any(arms) and [v[0] for v in full] == [[1,0],[1,0],[0,1],[0,1],[1,1]], "bridge fixture supports changed")
        require(len(c["bridge_base"]) == 2, "bridge fixture lacks two blocks")
        base_width = 4*sum(d)+d[0]  # 4 exclusive owners + two varied-axis bridge columns
        for i,m in enumerate(c["bridge_base"]):
            a,b = m["rows"],m["columns"]
            require(len(a) == len(b) == 13 and all(16*i <= j < 16*(i+1) for j in a)
                    and index_list(a,32) and index_list(b,base_width), "invalid bridge base minor")
            val = bareiss([[A[j][k] for k in b] for j in a])
            require(val != 0, "singular bridge base minor")
            print(f"  bridge base {i}: det={val} (certifies rank 13)")
    return t,expect,det,det % p

def main():
    with open(sys.argv[1], encoding="utf-8") as f:
        cases = json.load(f)
    for c in cases:
        t,e,d,m = verify(c)
        print(f"{c['name']}: verified minor {t}; expected cap {e}; det={d}; mod {c['modulus']}={m}; no_first_split={c['no_first_split']}")
    print(f"PASS {len(cases)} exact minors. A lower-only record is not an upper-bound certificate.")

if __name__ == "__main__":
    main()
