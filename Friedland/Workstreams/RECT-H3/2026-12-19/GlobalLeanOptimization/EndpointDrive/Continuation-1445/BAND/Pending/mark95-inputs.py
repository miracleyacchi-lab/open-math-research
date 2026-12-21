"""Produce exact word inputs for the mark-95 physical-arm proof, not a rank rerun."""
import hashlib
import json
import sys
from pathlib import Path
import numpy as np

p = 1009
infile = Path(sys.argv[1])
out = Path(sys.argv[2])
data = np.load(infile, allow_pickle=False)
assert data["labels"][0] == 95
X,Y,N = data["x"][95], data["y"][95], data["pairN"].reshape(13,13,34)
C = data["localC"][0]
K = data["localK"][0]
pivots = data["local_pivots"][0]
assert pivots.tolist() == list(range(24))
def word(v):
    assert all(0 <= int(d) < 2**26 for d in v)
    return hex(sum(int(d) << (26*f) for f,d in enumerate(v)))
def sheet(rows, coord):
    z = []
    for i, nrows in enumerate(rows):
        e = coord @ nrows
        assert np.array_equal(e % p, C[len(z)+(0 if coord is Y else 12)])
        w = [word(n) for n in nrows]
        red, quo = word(e % p), word(e // p)
        assert sum(int(c)*int(q,16) for c,q in zip(coord,w)) == int(red,16)+p*int(quo,16)
        z.append(dict(arm=i+1, weights=coord.tolist(), source_words=w, residue_word=red, quotient_word=quo))
    return z
# Recover the specific inverse for the already-pinned leading 24 pivot columns.
# This does not compute or use a new rank or choose a new set of columns.
D, U = C[:,:24].copy(), np.eye(24,dtype=np.int64)
for i in range(24):
    j = i + int(np.flatnonzero(D[i:,i])[0])
    D[[i,j]] = D[[j,i]]
    U[[i,j]] = U[[j,i]]
    a = pow(int(D[i,i]),-1,p)
    D[i] = D[i]*a % p
    U[i] = U[i]*a % p
    e = D[:,i].copy()
    e[i] = 0
    D = (D-np.outer(e,D[i])) % p
    U = (U-np.outer(e,U[i])) % p
M = U @ C
W = M % p
assert np.array_equal(W[:,:24],np.eye(24,dtype=np.int64))
assert np.array_equal(W[:,24:],(-K[:24])%p)
cw = [word(v) for v in C]
norm = []
for a,v in zip(U,M):
    rw,qw = word(v % p),word(v // p)
    assert sum(int(c)*int(d,16) for c,d in zip(a,cw)) == int(rw,16) + p*int(qw,16)
    norm.append(dict(left_row=a.tolist(),residue_word=rw,quotient_word=qw))
r = dict(input_sha256=hashlib.sha256(infile.read_bytes()).hexdigest(),
    mark=95,pivot_indices=pivots.tolist(), radix_width=26,
    x_arms=sheet(N[1:],Y), y_arms=sheet(N.transpose(1,0,2)[1:],X),
    physical_arm_result_words=cw, normalized_left_rows=norm,
    normalized_null_columns=K.tolist())
out.write_text(json.dumps(r,indent=2)+'\n')
