"""Unchanged NumPy-only elimination function extracted from the recorded source.

Only rref is reused; the actual tangent builder is new and independent.
"""
import numpy as np

def rref(matrix, prime):
    a = np.array(matrix, dtype=np.int64, copy=True) % prime
    row = 0
    pivots = []
    for col in range(a.shape[1]):
        nz = np.flatnonzero(a[row:, col])
        if len(nz) == 0:
            continue
        other = row + int(nz[0])
        a[[row, other]] = a[[other, row]]
        a[row] = a[row] * pow(int(a[row, col]), -1, prime) % prime
        ids = np.arange(len(a)) != row
        a[ids] = (a[ids] - a[ids, col, None] * a[row]) % prime
        pivots.append(col)
        row += 1
        if row == len(a):
            break
    return a, pivots
