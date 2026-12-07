#!/usr/bin/env python3
"""Exact certificate for the local canonical-ownership obstruction only."""
import json
from hashlib import sha256
from pathlib import Path


def factor(n):
    out = {}
    q = 2
    while q*q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q = 3 if q == 2 else q+2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def main():
    p = 19213
    vertices = [7, 13, 19, 37, 739, 19213]
    assert all(factor(q) == {q:1} for q in vertices)
    rows = {q:factor(q+1) for q in vertices}
    assert {r for f in rows.values() for r in f if r not in (2,5)} <= set(vertices)
    for q in vertices:
        assert (q == p) + sum(f.get(q, 0) for f in rows.values()) == 1
    assert sum(f.get(5,0) for f in rows.values()) == 2
    order = 6404
    assert pow(2, order, p) == 1
    for q in factor(order):
        assert pow(2, order//q, p) != 1
    assert pow(2, order//2, p) == p-1
    s = 1601
    assert order == 4*s and s % 8 == 1
    assert (pow(2,s,p)+pow(2,(s+1)//2,p)+1) % p == 0
    assert (pow(2,s,p)-pow(2,(s+1)//2,p)+1) % p != 0
    assert 2**3+2**2+1 == 13
    assert (pow(2,2*s,13)+1) % 13 != 0
    out = {
        "status":"PASS",
        "scope":"single complete ordinary component; not a full binary source or E/H2 example",
        "root":p,
        "root_order_two":order,
        "canonical_C_index":s,
        "internal_canonical_B_root":13,
        "canonical_B_index":3,
        "vertices":vertices,
        "rows":rows,
        "total_five_charge":2,
        "full_binary_source_admissibility_asserted":False,
        "H2_solved":False,
        "script_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
