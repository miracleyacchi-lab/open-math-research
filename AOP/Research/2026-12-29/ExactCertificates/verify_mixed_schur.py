#!/usr/bin/env python3
"""Check a compressed mixed-owner Schur certificate of rank 30.
python3 verify_mixed_schur.py mixed_schur_binary5.json
No reconstruction or checking of the 30-by-30 parent determinant is needed.
"""
import json
import sys
from verify_certificates import bareiss, index_list, matrix, require

def verify(c):
    d, o, a = c["dimension"], c["owners"], c["arms"]
    require(d == [2]*5 and not any(a) and [x[0] for x in o] == [[1,0],[1,0],[0,1],[0,1],[1,1]], "wrong physical support")
    J, p = c["mixed_columns"], c["modulus"]
    # Fifth owner off-axis columns using one nonzero coordinate as gauge in each rest factor.
    require(J == [43,45,47,48] and p == 101, "wrong gauge columns or proof field")
    A = matrix(d,o,a)
    require(len(c["parts"]) == 2, "missing side")
    dets, quotient = [], []
    for side, b in enumerate(c["parts"]):
        I, K, R, Z = b["base_rows"], b["base_cols"], b["keep"], b["solve"]
        require(len(I) == len(K) == len(Z) == 13 and all(len(row) == 4 for row in Z), "wrong block sizes")
        require(index_list(K,42) and index_list(I+R,32)
                and sorted(I+R) == list(range(16*side,16*(side+1))), "wrong base rows or columns")
        opposite = range(16*(1-side),16*(2-side))
        require(all(A[i][j] == 0 for i in opposite for j in K), "nonzero cross-block base")
        D = [[A[i][j] for j in K] for i in I]
        resid = bareiss(D) % p
        require(resid != 0, "base pivot determinant vanished")
        require(all((sum(D[t][k]*Z[k][j] for k in range(13))-A[i][u]) % p == 0
                    for t,i in enumerate(I) for j,u in enumerate(J)), "wrong compressed solve")
        S = [[(A[i][u] - sum(A[i][v]*Z[k][j] for k,v in enumerate(K))) % p
              for j,u in enumerate(J)] for i in R]
        require(S == b["residual"], "residual differs from literal Jacobian")
        quotient.extend(S)
        dets.append(resid)
    rows = c["quotient_pivot"]
    require(len(rows) == 4 and index_list(rows,len(quotient)), "invalid 4-by-4 residual rows")
    small = [quotient[i] for i in rows]
    resid = bareiss(small) % p
    require(resid != 0, "residual lost rank")
    parent = dets[0]*dets[1]*resid % p
    require(parent != 0, "parent rank failed")
    print(f"base det residues={dets}; selected 4-by-4 residual={small}; det mod {p}={resid}")
    print(f"PASS: parent rank >= 13+13+4 = 30; parent minor det mod {p}={parent} by block elimination")
    return parent

if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf-8") as f:
        verify(json.load(f))
