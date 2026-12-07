#!/usr/bin/env python3
"""Reconstruct raw radial and mixed-head equations, without Schur producers.

This checks the new fixed gadget and a genuine padded dimension in each regime.
It is a finite exact check of the symbolic proof, not its arbitrary-s replacement.
"""
from pathlib import Path
import json
import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def reduction_rank_and_residual(mat, rhs, prime):
    """Descending pivot-column order; independently eliminate homogeneous cols."""
    n, d = mat.shape
    joined = np.concatenate((mat % prime, rhs % prime), axis=1).astype(np.int64)
    row = 0
    for col in range(d - 1, -1, -1):
        nz = np.flatnonzero(joined[row:, col])
        if not len(nz):
            continue
        pivot = row + int(nz[0])
        joined[[row, pivot]] = joined[[pivot, row]]
        joined[row] = joined[row] * pow(int(joined[row, col]), -1, prime) % prime
        remaining = np.flatnonzero(joined[row+1:, col]) + row + 1
        if len(remaining):
            joined[remaining] = (joined[remaining] -
                joined[remaining, col:col+1] * joined[row]) % prime
        row += 1
        if row == n:
            break
    return row, joined[row:, d:]


def det3(a, p):
    a = [[int(v) for v in r] for r in a]
    return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
            -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
            +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0])) % p


def make(kind, u, p):
    data = json.loads((ROOT/'geometry'/f'{kind}_uniform_gadget.json').read_text())
    nu = 1 if kind == 'nu1' else 3
    s = 2*u if nu == 1 else 2*u+1
    a, h = 2*s+1, s+(nu == 3)
    k = u+1 if nu == 1 else 3*u+3
    a0, k0 = data['a0'], data['k0']
    nodes = list(range(1, a+1))
    # Coordinate order is reserved powers, star, optional extra.
    yc = list(range(s+1, 2*s))
    zc = list(range(3, s+2))
    ytail = np.array([[pow(t, d, p) for d in yc]+[pow(t, 3, p)]+([0] if nu == 3 else [])
                     for t in nodes], dtype=np.int64)
    ztail = np.array([[pow(t, d, p) for d in zc]+[t % p]+([0] if nu == 3 else [])
                     for t in nodes], dtype=np.int64)
    stars = s-1
    xm = np.zeros((a, k), dtype=np.int64)
    xm[:a0, :k0] = np.array(data['X'], dtype=np.int64) % p
    ym, zm = np.zeros((k, h), dtype=np.int64), np.zeros((k, h), dtype=np.int64)
    if nu == 1:
        ym[:k0, stars] = zm[:k0, stars] = 1
    else:
        ym[:k0, stars:] = np.array(data['Y'], dtype=np.int64) % p
        zm[:k0, stars:] = np.array(data['Z'], dtype=np.int64) % p
    for block in range(u-3):
        first = a0 + 4*block
        label = k0 + (1 if nu == 1 else 3)*block
        xm[first:first+4, label] = 1
        ym[label, stars] = zm[label, stars] = 1
        if nu == 3:
            xm[first:first+2, label+1] = 1
            xm[first+2:first+4, label+2] = 1
            ym[label+1:label+3, stars+1] = zm[label+1:label+3, stars+1] = 1
    alpha = np.zeros((a, 3), dtype=np.int64)
    alpha[:a0] = np.array(data['A'], dtype=np.int64) % p
    beta = [yc.index(d) for d in (s+1, s+2, s+3)]
    chi = [zc.index(d) for d in (4, 6, 5)]
    assert np.all((xm.T @ alpha) % p == 0)
    assert not np.any(ym[:, beta]) and not np.any(zm[:, chi])
    # 000,100,200,010,020,001,002 are the seven actual core tensors.
    tensor_indices = [(0,0,0),(1,0,0),(2,0,0),(0,1,0),(0,2,0),(0,0,1),(0,0,2)]
    d = a*(2*h+1)
    rows, values = [], []
    for i in range(a):
        offset = i*(2*h+1)
        for j in range(a):
            if j == i:
                continue
            dy, dz = (ytail[j]-ytail[i]) % p, (ztail[j]-ztail[i]) % p
            dt = (nodes[j]-nodes[i]) % p
            ds = (nodes[j]**2-nodes[i]**2) % p
            row = np.zeros(d, dtype=np.int64)
            row[offset:offset+h] = dt*dz % p
            row[offset+h:offset+2*h] = ds*dy % p
            row[offset+2*h] = dt*ds % p
            rows.append(row)
            values.append([int(alpha[i, aa])*int(dy[beta[bb]])*int(dz[chi[cc]]) % p
                           for aa,bb,cc in tensor_indices])
    for l in range(k):
        for arm in range(4):
            row = np.zeros(d, dtype=np.int64)
            val = [0]*7
            for i in range(a):
                x = int(xm[i,l])
                offset = i*(2*h+1)
                if arm in (0,1):
                    row[offset:offset+h] = x*(nodes[i] if arm == 1 else 1)*zm[l] % p
                else:
                    row[offset+h:offset+2*h] = x*(nodes[i]**2 if arm == 3 else 1)*ym[l] % p
                for col,(aa,bb,cc) in enumerate(tensor_indices):
                    if arm == 1:
                        val[col] += x*int(alpha[i,aa])*int(ytail[i,beta[bb]])*int(zm[l,chi[cc]])
                    elif arm == 3:
                        val[col] += x*int(alpha[i,aa])*int(ym[l,beta[bb]])*int(ztail[i,chi[cc]])
            rows.append(row)
            values.append([v % p for v in val])
    matrix = np.array(rows, dtype=np.int64)
    rhs = np.array(values, dtype=np.int64)
    assert matrix.shape == (d+3,d)
    rank, res = reduction_rank_and_residual(matrix, rhs, p)
    assert rank == d, (kind,u,p,rank,d)
    assert res.shape == (3,7)
    types = {'AA':[0,1,2], 'BB':[0,3,4], 'CC':[0,5,6],
             'AB':[0,1,3], 'AC':[0,1,5], 'BC':[0,3,5]}
    minors = {name:det3(res[:,cols],p) for name,cols in types.items()}
    assert all(minors.values()), (kind,u,p,minors)
    return dict(kind=kind,u=u,s=s,a=a,h=h,k=k,prime=p,
                homogeneous_rows=d+3,homogeneous_columns=d,rank=rank,
                six_augmented_ranks={name:d+3 for name in types},
                six_residual_determinants=minors,
                producer_matrices_or_kernels_used=False)


def main():
    output=[]
    for kind in ['nu1','nu3']:
        for u in [3,4]:
            for p in [1009,1013]:
                item=make(kind,u,p)
                output.append(item)
                print('RAW_LITERAL_SIX_PLANES_PASS',kind,u,p,item['rank'],item['six_residual_determinants'],flush=True)
    result=dict(status='PASS',configurations=len(output),augmented_rank_tests=6*len(output),
                proof_scope='finite literal-equation controls; arbitrary dimension follows from the symbolic proof and exact exponential certificates',results=output)
    (ROOT/'root'/'LITERAL_UNIFORM_CHECKS.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    main()
