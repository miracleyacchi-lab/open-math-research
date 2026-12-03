#!/usr/bin/env python3
"""Independent tangent matrix builder (Kronecker) and transposed elimination over F_103."""
import hashlib
import json
import sys
from pathlib import Path
import numpy as np
from check_tangent import factors, rank_mod_numba

PRIME=103

def independently_build(m):
    x,y,z=factors(m)
    r=len(x)
    d=7*m*m
    A=np.zeros((d,r*(7+2*m)),dtype=np.int64)
    e7=np.eye(7,dtype=np.int64)
    em=np.eye(m,dtype=np.int64)
    for t in range(r):
        o=t*(7+2*m)
        for i in range(7): A[:,o+i]=np.kron(e7[i],np.kron(y[t],z[t]))%PRIME
        for j in range(m): A[:,o+7+j]=np.kron(x[t],np.kron(em[j],z[t]))%PRIME
        for k in range(m): A[:,o+7+m+k]=np.kron(x[t],np.kron(y[t],em[k]))%PRIME
    return A

def main():
    for m in map(int,sys.argv[1:]):
        A=independently_build(m)
        rank=int(rank_mod_numba(np.ascontiguousarray(A.T),PRIME))
        full=rank==A.shape[0]
        print(json.dumps({"m":m,"prime":PRIME,"builder":"independent_kronecker","elimination":"transpose_and_row_echelon","rows":A.shape[0],"cols":A.shape[1],"rank":rank,"full":full},sort_keys=True),flush=True)
        if not full:raise SystemExit(1)
    print('SECOND_PRIME_AND_TRANSPOSE_CHECK_OK',flush=True)
if __name__=='__main__':main()
