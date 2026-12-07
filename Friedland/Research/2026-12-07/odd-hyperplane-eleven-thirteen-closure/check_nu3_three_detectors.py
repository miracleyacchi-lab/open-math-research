#!/usr/bin/env python3
"""Exact audit of the strengthened actual three-column Schur detector."""

import json
import numpy as np
from check_nu3_detector import rank_mod


def audit(u, prime):
    a, h, k, s = 4*u+3, 2*u+2, 3*u+3, 2*u+1
    nodes = list(range(1, a+1))
    ys = [np.array([pow(t, e, prime) for e in range(s+1, 2*s)]
                   + [pow(t, 3, prime), 0], dtype=np.int64) for t in nodes]
    zs = [np.array([pow(t, e, prime) for e in range(3, s+2)]
                   + [t, 0], dtype=np.int64) for t in nodes]
    alpha = [1, 1, -2] + [0]*(a-3)
    width, columns = 2*h+1, a*(2*h+1)
    rows = []
    for i, ti in enumerate(nodes):
        for j, tj in enumerate(nodes):
            if i == j:
                continue
            dt, ds = (tj-ti) % prime, (tj*tj-ti*ti) % prime
            row = np.zeros(columns+3, dtype=np.int64)
            row[i*width:i*width+h] = dt*(zs[j]-zs[i]) % prime
            row[i*width+h:i*width+2*h] = ds*(ys[j]-ys[i]) % prime
            row[i*width+2*h] = dt*ds % prime
            row[columns] = alpha[i]*int(ys[j][0]-ys[i][0])*int(zs[j][1]-zs[i][1]) % prime
            rows.append(row)
    marks = []
    star, extra = h-2, h-1
    marks.extend([([(0, 1), (1, 1), (2, 1)], star),
                  ([(0, 1), (1, -1)], extra),
                  ([(0, 2), (2, 1)], extra)])
    for group in range(u):
        ids = [(i, 1) for i in range(3+4*group, 7+4*group)]
        marks.extend([(ids, star), (ids[:2], extra), (ids[2:], extra)])
    assert len(marks) == k
    for entries, coord in marks:
        assert sum(alpha[i]*weight for i, weight in entries) == 0
        for which in range(4):
            row = np.zeros(columns+3, dtype=np.int64)
            for i, weight in entries:
                t = nodes[i]
                if which < 2:
                    row[i*width+coord] = weight*(1 if which == 0 else t)
                else:
                    row[i*width+h+coord] = weight*(1 if which == 2 else t*t)
                if coord == extra and which == 1:
                    row[columns+1] += weight*alpha[i]*int(ys[i][0])
                if coord == extra and which == 3:
                    row[columns+2] += weight*alpha[i]*int(zs[i][1])
            rows.append(row % prime)
    mat = np.asarray(rows, dtype=np.int64)
    homogeneous_rank = rank_mod(mat[:, :columns], prime)
    augmented_rank = rank_mod(mat, prime)
    assert mat.shape == (columns+3, columns+3)
    assert homogeneous_rank == columns
    assert augmented_rank == columns+3
    values = [
        (49+304*pow(2, s, prime)-1458*pow(3, s, prime))*pow(11, -1, prime) % prime,
        (4*pow(2, s+1, prime)-2*pow(3, s+1, prime)-2) % prime,
        -240 % prime,
    ]
    assert all(values)
    return dict(u=u, a=a, h=h, k=k, prime=prime, rows=mat.shape[0],
                homogeneous_columns=columns, homogeneous_rank=homogeneous_rank,
                three_column_augmented_rank=augmented_rank, detector_values=values)


if __name__ == "__main__":
    for u in (2, 3, 4):
        for prime in (1009, 1013):
            print(json.dumps(audit(u, prime)), flush=True)
    print("PASS: 6 actual three-column detector checks; no arbitrary three-rows-per-block claim.")
