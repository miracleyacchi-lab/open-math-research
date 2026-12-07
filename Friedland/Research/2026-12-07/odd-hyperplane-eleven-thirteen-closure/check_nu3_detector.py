#!/usr/bin/env python3
"""Exact finite-field audit of the literal radial/head detector equations.

This checks the specialization used in nu3_schur_hyperplane_span.md.
It does not test or claim full rank of the original a*m*m Jacobian.
"""

import json
import numpy as np


def rank_mod(matrix, prime):
    mat = np.asarray(matrix, dtype=np.int64).copy() % prime
    rank = 0
    for col in range(mat.shape[1]):
        candidates = np.flatnonzero(mat[rank:, col])
        if not len(candidates):
            continue
        pivot = rank + int(candidates[0])
        mat[[rank, pivot]] = mat[[pivot, rank]]
        mat[rank, col:] = (mat[rank, col:] * pow(int(mat[rank, col]), -1, prime)) % prime
        if rank + 1 < mat.shape[0]:
            coeffs = mat[rank + 1:, col].copy()
            mat[rank + 1:, col:] = (
                mat[rank + 1:, col:]
                - coeffs[:, None] * mat[rank, col:][None, :]
            ) % prime
        rank += 1
        if rank == mat.shape[0]:
            break
    return rank


def audit(u, prime):
    a, h, k, s = 4*u+3, 2*u+2, 3*u+3, 2*u+1
    nodes = list(range(1, a+1))
    ys = [np.array([pow(t, e, prime) for e in range(s+1, 2*s)]
                   + [pow(t, 3, prime), 0], dtype=np.int64) for t in nodes]
    zs = [np.array([pow(t, e, prime) for e in range(3, s+2)]
                   + [t, 0], dtype=np.int64) for t in nodes]
    alpha = [1, -1] + [0]*(a-2)
    width = 2*h+1
    columns = a*width
    rows = []
    # Equation (6), multiplied by (t_j-t_i)(s_j-s_i), with s_i=t_i^2.
    for i, ti in enumerate(nodes):
        for j, tj in enumerate(nodes):
            if i == j:
                continue
            dt, ds = (tj-ti) % prime, (tj*tj-ti*ti) % prime
            row = np.zeros(columns+1, dtype=np.int64)
            row[i*width:i*width+h] = dt*(zs[j]-zs[i]) % prime
            row[i*width+h:i*width+2*h] = ds*(ys[j]-ys[i]) % prime
            row[i*width+2*h] = dt*ds % prime
            # F_i = alpha_i * Y_reserved(exponent s+1) * Z_reserved(exponent4).
            row[-1] = alpha[i]*int(ys[j][0]-ys[i][0])*int(zs[j][1]-zs[i][1]) % prime
            rows.append(row)
    marks = []
    star, extra = h-2, h-1
    marks.extend([([0, 1, 2], star), ([0, 1], extra), ([2], extra)])
    for group in range(u):
        ids = list(range(3+4*group, 7+4*group))
        marks.extend([(ids, star), (ids[:2], extra), (ids[2:], extra)])
    assert len(marks) == k
    # Exact four mixed head rows (9). Detector corrections vanish on star/E.
    for ids, coord in marks:
        for which in range(4):
            row = np.zeros(columns+1, dtype=np.int64)
            for i in ids:
                t = nodes[i]
                if which < 2:
                    row[i*width+coord] = 1 if which == 0 else t
                else:
                    row[i*width+h+coord] = 1 if which == 2 else t*t
            rows.append(row % prime)
    mat = np.asarray(rows, dtype=np.int64)
    homogeneous_rank = rank_mod(mat[:, :-1], prime)
    augmented_rank = rank_mod(mat, prime)
    assert mat.shape == (columns+3, columns+1)
    assert homogeneous_rank == columns
    assert augmented_rank == columns+1
    detector = (49-304*pow(2, s, prime))*pow(11, -1, prime) % prime
    assert detector != 0
    return dict(u=u, a=a, h=h, k=k, prime=prime, rows=mat.shape[0],
                homogeneous_columns=columns, homogeneous_rank=homogeneous_rank,
                augmented_rank=augmented_rank, detector_value=detector,
                hyperplane_quotient_margin=(h-2)**2-(k-1))


if __name__ == "__main__":
    for u in (2, 3, 4):
        for prime in (1009, 1013):
            print(json.dumps(audit(u, prime)), flush=True)
    print("PASS: 6 literal radial/head augmented detector checks; no original dense Jacobian claim.")
