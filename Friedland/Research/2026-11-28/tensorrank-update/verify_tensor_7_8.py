#!/usr/bin/env python3
"""Independently verify the GF(2) tangent rank certificate for (7,8,8)."""
from pathlib import Path
import re
import sys

FILENAME = Path(__file__).with_name(
    "Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R1.H1.lean"
)

def get_array(source, name):
    m = re.search(r"private def " + re.escape(name) +
                  r" : Array ℕ\s*:=\s*#\[(.*?)\]", source, re.S)
    if m is None:
        raise ValueError(f"Array {name} missing")
    return [int(part.strip(), 0) for part in m.group(1).split(",") if part.strip()]

def main():
    source = FILENAME.read_text("utf-8")
    x = get_array(source, "xWords")
    y = get_array(source, "yWords")
    z = get_array(source, "zWords")
    col = get_array(source, "colWords")
    right = get_array(source, "rightMasks")
    a, b, r = 7, 8, 22
    nrows, ncols = a * b * b, r * (a + 2*b)
    assert len(x) == len(y) == len(z) == r
    assert len(col) == ncols and len(right) == nrows

    # Reconstruct every tangent-matrix column independently from the factor vectors.
    expected = [0] * ncols
    for i in range(a):
        for j in range(b):
            for k in range(b):
                pos = i*b*b + j*b + k
                for t in range(r):
                    off = t*(a+2*b)
                    if (y[t] >> j) & 1 and (z[t] >> k) & 1:
                        expected[off+i] |= 1 << pos
                    if (x[t] >> i) & 1 and (z[t] >> k) & 1:
                        expected[off+a+j] |= 1 << pos
                    if (x[t] >> i) & 1 and (y[t] >> j) & 1:
                        expected[off+a+b+k] |= 1 << pos
    assert col == expected, "Tangent coefficients do not match the embedded column words"

    # Verify A * B = I over GF(2), where each right inverse column is an XOR mask.
    for i,mask in enumerate(right):
        acc = 0
        while mask:
            bit = mask & -mask
            j = bit.bit_length()-1
            assert j < ncols
            acc ^= col[j]
            mask ^= bit
        assert acc == (1 << i), f"Right-inverse column {i} failed"
    print(f"OK: {nrows}x{ncols} GF(2) tangent matrix, exact full rank {nrows}")
    print("OK: all 448 right-inverse columns verified (A B = I)")

if __name__ == "__main__":
    main()
