#!/usr/bin/env python3
"""Optional exact mod-1009 checks; the theorem is proved in PROOF.md."""
import argparse
import numpy as np

P = 1009

def eliminate(data, null=False):
    mat = np.array(data, dtype=np.int64, copy=True)
    H, W = mat.shape
    row, pivots = 0, []
    for col in range(W):
        nonzero = np.flatnonzero(mat[row:, col])
        if not len(nonzero):
            continue
        cand = row + nonzero[0]
        mat[[row, cand]] = mat[[cand, row]]
        mat[row, col:] = mat[row, col:] * pow(int(mat[row,col]), -1, P) % P
        start = 0 if null else row+1
        coeff = mat[start:, col].copy()
        if null:
            coeff[row] = 0
        mat[start:, col:] = (mat[start:, col:] - coeff[:, None]*mat[row, col:]) % P
        pivots.append(col)
        row += 1
        if row == H:
            break
    if not null:
        return row
    free = [c for c in range(W) if c not in set(pivots)]
    out = np.zeros((len(free),W), dtype=np.int64)
    out[:,free] = np.eye(len(free), dtype=np.int64)
    out[:,pivots] = -mat[:row,free].T % P
    return out

def check(a,b,c,k,t,off):
    s = 20261215
    def draw(*shape):
        nonlocal s
        arr = []
        for _ in range(int(np.prod(shape))):
            s = (1664525*s+1013904223) % 2**32
            arr.append(s%P)
        return np.array(arr, dtype=np.int64).reshape(shape)
    Y, Z = draw(a,k,b), draw(a,k,c)
    EY, EZ = draw(t,b), draw(t,c)
    J, F = k*(k-1), (b-k)*(c-k)-(a*k+t-k)
    Q = np.zeros((a*F,a*J),dtype=np.int64)
    pairs = [(v,u) for v in range(k) for u in range(k) if v!=u]
    for j in range(a):
        yb, zb = eliminate(Y[j],True), eliminate(Z[j],True)
        assert len(yb)==b-k and len(zb)==c-k
        YJ, ZJ = Y@yb.T%P, Z@zb.T%P
        E1, E2 = EY@yb.T%P, EZ@zb.T%P
        diagonal = np.concatenate(((YJ[:,:,:,None]*ZJ[:,:,None,:]).reshape(a*k,-1),
                                   (E1[:,:,None]*E2[:,None,:]).reshape(t,(b-k)*(c-k))))
        W = eliminate(diagonal % P,True)
        assert W.shape[0] == F
        for distance in range(1,a):
            i = (j+distance)%a
            ds = draw(k)
            if distance>off:
                continue
            x = np.array([(np.outer(YJ[i,v],ZJ[i,u])*(ds[v]-ds[u])).flatten()%P for v,u in pairs])
            Q[j*F:(j+1)*F,i*J:(i+1)*J] = W@x.T%P
    return eliminate(Q), a*F

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--stress-even',action='store_true',help='also check m=4 (2112 square)')
    args=parser.parse_args()
    cases = [
        ((9,9,32,6,0,2), (216,270)),
        ((9,9,32,6,0,3), (270,270)),
        ((5,9,15,5,0,2), (100,100)),    # e=2, not just one dual line per mark
        ((5,9,15,5,2,2), (90,90)),     # two extra first-axis arms
    ]
    if args.stress_even:
        cases.append(((16,16,90,12,0,4),(2112,2112)))
    for inp,want in cases:
        got=check(*inp)
        print(f"{inp}: {got[0]}/{got[1]}",flush=True)
        assert got==want, (inp,got,want)
if __name__=='__main__':
    main()
