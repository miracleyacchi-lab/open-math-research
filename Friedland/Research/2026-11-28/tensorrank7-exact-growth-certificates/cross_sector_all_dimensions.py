#!/usr/bin/env python3
"""Unimodular cross-sector matrices for every first dimension a>=2.

Uses 2- and 3-dimensional integer blocks; all inverses are integral.
No randomness or external libraries. For sample values independently computes
full integer matrix products AB=BA=I and exact determinants of small blocks.
"""
from fractions import Fraction
from functools import reduce
import sys

TWO = (
    [[1, 0], [1, 0]], [[0, 1], [0, 1]],
    [[1, 0], [0, 1]], [[1, 0], [0, 1]],
)
THREE = (
    [[0, 0, 1], [0, 1, 0], [1, 0, 0]],
    [[0, 1, 1], [1, 0, 1], [1, 1, 0]],
    [[0, 1], [1, 0], [1, 1]],
    [[0, 1], [1, 0], [1, 1]],
)

def matrix_factors(factors):
    x1, x2, y, z = factors
    a = len(x1)
    assert len(x2) == len(y) == len(z) == a
    return [[
        (int(j == direction) * x2[t][i] * z[t][k] if direction < 2
         else int(k == direction-2) * x1[t][i] * y[t][j])
        for t in range(a) for direction in range(4)
    ] for i in range(a) for j in range(2) for k in range(2)]

def inverse_fraction(matrix):
    n = len(matrix)
    work = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)]
            for i, r in enumerate(matrix)]
    det = Fraction(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if work[i][j]), None)
        assert pivot is not None, f'singular at index {j}'
        if pivot != j:
            work[j], work[pivot] = work[pivot], work[j]
            det = -det
        p = work[j][j]
        det *= p
        work[j] = [x/p for x in work[j]]
        for i in range(n):
            if i == j: continue
            factor = work[i][j]
            if factor:
                work[i] = [x - factor*y for x,y in zip(work[i],work[j])]
    return det, [row[n:] for row in work]

def full_witness(a):
    assert a >= 2
    block_sizes = ([3] if a % 2 else []) + [2] * ((a - (3 if a % 2 else 0)) // 2)
    assert sum(block_sizes) == a
    X1, X2, Y, Z = [], [], [], []
    B = [[0 for _ in range(4*a)] for _ in range(4*a)]
    offset=0
    for n in block_sizes:
        block = THREE if n == 3 else TWO
        x1,x2,y,z = block
        det, inv = inverse_fraction(matrix_factors(block))
        assert det == (1 if n == 3 else -1)
        assert all(x.denominator == 1 for row in inv for x in row)
        for t in range(n):
            X1.append([0]*offset+x1[t]+[0]*(a-offset-n))
            X2.append([0]*offset+x2[t]+[0]*(a-offset-n))
            Y.append(y[t]); Z.append(z[t])
        for i in range(4*n):
            for j in range(4*n):
                B[4*offset+i][4*offset+j] = int(inv[i][j])
        offset+=n
    A = matrix_factors((X1,X2,Y,Z))
    return block_sizes, A, B, (X1,X2,Y,Z)

def check(a):
    blocks,A,B,_=full_witness(a)
    n=4*a
    for i in range(n):
        for j in range(n):
            assert sum(A[i][k]*B[k][j] for k in range(n)) == int(i==j)
            assert sum(B[i][k]*A[k][j] for k in range(n)) == int(i==j)
    assert all(x in (-1,0,1) for row in B for x in row)
    print(f'a={a}, blocks={blocks}, rows={n}, columns={n}, AB=BA=I (over integers)')

if __name__ == '__main__':
    values=list(map(int,sys.argv[1:])) if len(sys.argv)>1 else list(range(2,16))
    for a in values: check(a)
