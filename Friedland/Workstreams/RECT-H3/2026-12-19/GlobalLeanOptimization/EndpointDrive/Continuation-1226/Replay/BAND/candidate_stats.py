"""Estimate raw arithmetic counts; these are not Lean runtime or acceptance."""
from pathlib import Path
from hashlib import sha256
import json
import re
import sys

root, cpath = map(Path,sys.argv[1:3])
raw = cpath.read_bytes()
assert sha256(raw).hexdigest() == "6e749a58c46b0a9194bce24ce24f837606af9d0f9e1b3079a7b6af1ab0c60abb"
r = json.loads(raw)
n = r['dimension']
nf = 34
lo, up = iter(r['lower_left_row_major']), iter(r['upper_row_major'])
L = [[next(lo) if j<i else (1 if j==i else 0) for j in range(n)] for i in range(n)]
U = [[next(up) if j>=i else 0 for j in range(n)] for i in range(n)]
A_nnz=0
for i, pin in enumerate(r['source_rows']):
    data = (root/pin['source']).read_bytes()
    assert sha256(data).hexdigest()==pin['source_sha256']
    m = re.search(rb'def pairPilotRow'+str(i).encode()+rb'\s*:\s*Array Nat\s*:=\s*#\[([0-9,\s]+)\]',data)
    xs = list(map(int,m[1].split(b',')))
    assert len(xs)==n+nf
    A_nnz += sum(x != 0 for x in xs[:n])
lnz = [sum(L[i][j]!=0 for i in range(j+1,n)) for j in range(n)]
unz = [sum(U[j][i]!=0 for i in range(j+1,n)) for j in range(n)]
print('pivot nnz, strict lower nnz, strict upper nnz', A_nnz, sum(lnz), sum(unz))
print('triangular nonzero monomials',sum((l+1)*(u+1) for l,u in zip(lnz,unz)))
print('forward coefficient updates', sum(l*(n+nf-j) for j,l in enumerate(lnz)))
print('back-substitution bound',nf*sum(unz))
print('fused inverse + kernel unpruned upper bound',A_nnz*(n+nf))
