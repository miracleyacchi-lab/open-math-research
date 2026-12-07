#!/usr/bin/env python3
"""Finite exact consistency check of the symbolic adaptive-ideal proof.

This enumerates lower ideals of sizes at most seven. The arbitrary-size
statement is proved in ADAPTIVE_IDEAL_BOREL_AUDIT.md, not inferred here.
"""

import json
from pathlib import Path


def successors(ideal):
    candidates = {(0, 0, 0)}
    for point in ideal:
        for axis in range(3):
            q = list(point)
            q[axis] += 1
            candidates.add(tuple(q))
    for point in candidates - ideal:
        predecessors = []
        for axis in range(3):
            if point[axis]:
                q = list(point)
                q[axis] -= 1
                predecessors.append(tuple(q))
        if all(q in ideal for q in predecessors):
            yield frozenset((*ideal, point))


def check_one(ideal, d):
    projection = {(j, k) for i, j, k in ideal if i == 0}
    assert projection == {(j, k) for _, j, k in ideal}
    row_count = 1 + max(j for j, _ in projection)
    lengths = [sum(j == b for j, _ in projection) for b in range(row_count)]
    assert lengths == sorted(lengths, reverse=True)
    offsets = []
    p = 0
    for length in lengths:
        offsets.append(p)
        p += length
    assert p == len(projection) <= d
    encoded_projection = {offsets[j] + k for j, k in projection}
    assert encoded_projection == set(range(p))
    weights = [d * i + offsets[j] + k for i, j, k in ideal]
    assert len(weights) == len(set(weights)) == d
    s = d + 3
    for _, j, k in ideal:
        b = offsets[j]
        ell = 4 + k
        assert b + ell <= s
        coefficient = (ell + (b % 2)) // 2 - 1
        assert coefficient > 0
    # The used values extend to a permutation of every reserved coordinate.
    y_offsets = set(range(s - 1))
    z_powers = set(range(3, s + 2))
    assert set(offsets) <= y_offsets
    used_z = {4 + k for _, k in projection}
    assert used_z <= z_powers
    assert len(y_offsets - set(offsets)) >= d - len(offsets)
    assert len(z_powers - used_z) >= d - len(used_z)
    return p, max(weights)


def main():
    ideals = {frozenset()}
    rows = []
    for d in range(1, 8):
        ideals = {new for ideal in ideals for new in successors(ideal)}
        checked = [check_one(ideal, d) for ideal in ideals]
        rows.append({
            "surplus": d,
            "lower_ideal_count": len(ideals),
            "maximum_projection_size": max(p for p, _ in checked),
            "maximum_encoded_weight": max(w for _, w in checked),
            "tested_s": d + 3,
            "status": "pass",
        })
    assert [r["lower_ideal_count"] for r in rows] == [1, 3, 6, 13, 24, 48, 86]
    result = {
        "status": "pass",
        "method": "Independent direct enumeration and integer checks; no producer imports.",
        "scope": "Finite consistency controls, not the arbitrary-d proof.",
        "rows": rows,
    }
    target = Path(__file__).with_name("adaptive_ideal_checks.json")
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
