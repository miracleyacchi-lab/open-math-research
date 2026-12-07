#!/usr/bin/env python3
"""Single-format actual Schur column audit, not a format scan.

Reconstructs the first two saved blocks directly from all literal arms,
then examines their column matroids and additive-weight consecutive
triples. A third already saved block is used only if a triple vanishes
in both first blocks.
"""
from collections import Counter, defaultdict
import hashlib
from itertools import combinations, permutations
import json
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent/"schur_checks/a9_nu1_p1009_coordinate.json"
data = json.loads(SOURCE.read_text())
a, h, k, p, Z = (data[x] for x in ("a", "h", "k", "p", "Z"))
assert (a,h,k,p,Z,data["gamma"]) == (9,4,3,1009,99,3)
free = data["core_free_columns"]
coords = [(j//(h*h), j//h % h, j % h) for j in free]
K = np.asarray(data["core_kernel"], dtype=np.int64)
assert K.shape == (a*h*h,Z)
assert np.array_equal(K[free,:],np.eye(Z,dtype=np.int64))
assert int(np.count_nonzero(K)) == Z
expected = [(i,j,l) for i in range(a) for j in range(h) for l in range(h)
            if not (j == l and j < k) and
            not (i < k and (j == i or l == i))]
assert coords == expected


def eliminate(rows, prime, stop=None):
    A = np.asarray(rows,dtype=np.int64).copy() % prime
    row = 0
    for col in range(A.shape[1] if stop is None else stop):
        pivot = next((j for j in range(row,len(A)) if A[j,col]),None)
        if pivot is None:
            continue
        A[[row,pivot],:] = A[[pivot,row],:]
        A[row,:] = A[row,:]*pow(int(A[row,col]),-1,prime) % prime
        # Clear both directions; no source helper is imported.
        for j in range(len(A)):
            if j != row and A[j,col]:
                A[j,:] = (A[j,:]-int(A[j,col])*A[row,:]) % prime
        row += 1
        if row == len(A):
            break
    return A,row


def literal_schur(block):
    m = h+2
    border = [(i,j,l) for i in range(a) for j in range(m) for l in range(m)
              if j < 2 or l < 2]
    core = [(i,j+2,l+2) for i,j,l in coords]
    variables = border+core
    rows = []
    X = block["first_basis"]
    for zeta in range(a):
        x = [X[i][zeta] for i in range(a)]
        y = [1,block["t"][zeta]]+block["y_tails"][zeta]
        z = [1,block["s"][zeta]]+block["z_tails"][zeta]
        for axis in range(a):
            rows.append([y[j]*z[l] if i == axis else 0 for i,j,l in variables])
        for axis in range(m):
            rows.append([x[i]*z[l] if j == axis else 0 for i,j,l in variables])
        for axis in range(m):
            rows.append([x[i]*y[j] if l == axis else 0 for i,j,l in variables])
    for x,y0,z0 in data["marks"]:
        y,z = [0,0]+y0,[0,0]+z0
        for axis in (0,1):
            rows.append([x[i]*z[l] if j == axis else 0 for i,j,l in variables])
        for axis in (0,1):
            rows.append([x[i]*y[j] if l == axis else 0 for i,j,l in variables])
    E,rank_border = eliminate(rows,p,len(border))
    assert rank_border == len(border) == 180
    S,rk = eliminate(E[rank_border:,rank_border:],p)
    assert rk == 3
    actual = S[:rk,:].tolist()
    assert actual == block["schur_rows"]
    return actual


first = literal_schur(data["blocks"][0])
second = literal_schur(data["blocks"][1])
matrices = [first,second,data["blocks"][2]["schur_rows"]]
cols = [[tuple(M[i][j] for i in range(3)) for j in range(Z)] for M in matrices]


def cross(v,w):
    return ((v[1]*w[2]-v[2]*w[1])%p,
            (v[2]*w[0]-v[0]*w[2])%p,
            (v[0]*w[1]-v[1]*w[0])%p)


def det(cs,triple):
    u,v,w = (cs[j] for j in triple)
    z = cross(u,v)
    return sum(z[i]*w[i] for i in range(3))%p


single_zero = [[j for j,c in enumerate(C) if not any(c)] for C in cols[:2]]
pair_zero = [[pair for pair in combinations(range(Z),2)
              if not any(cross(C[pair[0]],C[pair[1]]))] for C in cols[:2]]
triple_zero = []
for C in cols[:2]:
    triple_zero.append([abc for abc in combinations(range(Z),3) if det(C,abc)==0])
common = sorted(set(triple_zero[0]).intersection(triple_zero[1]))
still_zero = [abc for abc in common if det(cols[2],abc)==0]
if common:
    assert literal_schur(data["blocks"][2]) == matrices[2]
assert not still_zero

patterns = []
for zeros in triple_zero:
    c = Counter()
    for tr in zeros:
        for axis,name in enumerate(("first","row","column")):
            if len({coords[j][axis] for j in tr}) == 1:
                c["same_"+name] += 1
    patterns.append(dict(c))

lex_schedules = []
for order in permutations(range(3)):
    sorted_cols = sorted(range(Z),key=lambda j:tuple(coords[j][axis] for axis in order))
    triples = [sorted_cols[j:j+3] for j in range(0,Z,3)]
    values = [det(cols[0],tr) for tr in triples]
    lex_schedules.append({"axis_order":order,"zero_count":sum(v==0 for v in values),
                          "triples":triples,"determinants":values})

natural = next(x for x in lex_schedules if x["axis_order"] == (0,1,2))
assert natural["zero_count"] == 0
assert [16*i+4*j+l for i,j,l in coords] == free
# Directly check one evaluation of the torus stack. Its general
# nonzero-polynomial proof uses the consecutive determinant certificate.
torus_base = 11
stack = []
for b in range(Z//3):
    for row in first:
        stack.append([v*pow(torus_base,b*weight,p)%p for v,weight in zip(row,free)])
_,torus_rank = eliminate(stack,p)

fiber_checks = []
for fixed in combinations(range(3),2):
    groups = defaultdict(list)
    for j,xyz in enumerate(coords):
        groups[tuple(xyz[x] for x in fixed)].append(j)
    deficient = []
    for key,indices in groups.items():
        A = [[first[i][j] for j in indices] for i in range(3)]
        _,rank = eliminate(A,p)
        if rank < min(3,len(indices)):
            deficient.append({"fixed":key,"columns":indices,"rank":rank})
    fiber_checks.append({"fixed_axes":fixed,"groups":len(groups),"deficient":deficient})

result = {
    "source":str(SOURCE.relative_to(HERE.parent.parent)),
    "source_sha256":hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "format":{"a":a,"h":h,"k":k,"gamma":3,"Z":Z,"q":33,"m":70,"prime":p},
    "literal_block_reconstructions":3 if common else 2,
    "zero_columns":single_zero,
    "dependent_pairs":pair_zero,
    "zero_triple_counts":list(map(len,triple_zero)),
    "zero_triples_first":triple_zero[0],
    "zero_triples_second":triple_zero[1],
    "triples_zero_in_both":common,
    "triples_still_zero_in_third":still_zero,
    "zero_triple_coordinate_patterns":patterns,
    "natural_additive_weights":{"first":[16*i for i in range(a)],
                                "row":[4*j for j in range(h)],
                                "column":list(range(h))},
    "natural_consecutive_triples":natural["triples"],
    "natural_consecutive_determinants":natural["determinants"],
    "lex_order_zero_counts":[{"order":x["axis_order"],"zeros":x["zero_count"]}
                             for x in lex_schedules],
    "fiber_checks":fiber_checks,
    "torus_evaluation":{"base":torus_base,"block_exponents":list(range(33)),
                        "rank":torus_rank,"expected":99},
    "scope":"One actual format only; all triple minors have a saved actual witness. No arbitrary-a rank claim.",
}
(HERE/"gamma3_column_results.json").write_text(json.dumps(result,indent=2)+"\n")
small={k:v for k,v in result.items() if k not in (
    "zero_triples_first","zero_triples_second","natural_consecutive_triples",
    "natural_consecutive_determinants","fiber_checks")}
small["fiber_deficiency_counts"]=[len(x["deficient"]) for x in fiber_checks]
print(json.dumps(small,sort_keys=True))
