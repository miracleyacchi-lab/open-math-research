#!/usr/bin/env python3
"""Exact transcription controls for the all-exponent actual nu1 chain proof."""
from hashlib import sha256
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
x, q = sp.symbols("x q")


def chain(u):
    b = 2*u+1
    nodes = [sp.Integer(2)**i for i in range(1, b+1)]
    D = sp.diag(*nodes)
    X = sp.zeros(u, b)
    for j in range(u):
        for i in (2*j, 2*j+1, 2*j+2):
            X[j, i] = 1
    v = sp.Matrix([
        sp.Rational(1, 2**(i//2)) if i % 2 == 0
        else -sp.Rational(3, 2**(i//2+1)) for i in range(b)
    ])
    w = sp.Matrix([
        sp.Rational(1, 2**(2*(i//2))) if i % 2 == 0
        else -sp.Rational(5, 2**(2*(i//2)+2)) for i in range(b)
    ])
    C = v.row_join(D**3*w)
    H = (X*D**3).col_join(X*D**4).col_join(X).col_join(X*D**2)
    A = sp.Matrix.hstack(*X.nullspace())
    return b, nodes, D, X, v, w, C, H, A


symbolic_records = []
for u in (2, 3):
    b, nodes, D, X, v, w, C, H, A = chain(u)
    assert X.rank() == u and H.rank() == b and C.rank() == 2
    assert X*v == sp.zeros(u, 1) and X*D*v == sp.zeros(u, 1)
    assert X*w == sp.zeros(u, 1) and X*D**2*w == sp.zeros(u, 1)
    ratios = [sp.cancel(C[i, 1]/C[i, 0]) for i in range(b)]
    assert all(ratios[i] < ratios[i+1] for i in range(b-1))
    assert all(C[[i, j], :].det() != 0 for i in range(b) for j in range(i+1, b))

    Dq = sp.diag(*[q**i for i in range(1, b+1)])
    Aq = X.col_join(X*Dq)
    expected_minor = (-1)**(u*(u-1)//2)*q**(u*u)*(q-1)**u
    assert sp.cancel(Aq[:, :2*u].det()-expected_minor) == 0
    kernel_q = sp.Matrix([
        q**(-(i//2)) if i % 2 == 0
        else -(q+1)*q**(-(i//2+1)) for i in range(b)
    ])
    assert all(sp.cancel(value) == 0 for value in Aq*kernel_q)

    Dx = sp.diag(*[x**i for i in range(1, b+1)])
    f1 = (x-1)*(x-2)/2
    f2 = (x-1)*(x-4)/4
    for j in range(u):
        assert sp.expand((X*Dx*v)[j]-x*f1*(x*x/2)**j) == 0
        assert sp.expand((X*Dx*w)[j]-x*f2*(x*x/4)**j) == 0
    minor = sp.factor((X*Dx*C)[:2, :].det())
    expected = 62*x**4*(x-2)*(x-1)*(2*x-1)*(8*x-1)
    assert sp.expand(minor-expected) == 0
    assert (X*D**(-4)*C).rank() == 2
    assert (C.row_join(D**4*A)).rank()-2 == u+1
    if u == 2:
        assert u+1 == b-2
    else:
        assert u+1 == b-3
        # Distinct hyperplanes: these exact checks only control the formulas;
        # arbitrary differences are covered by the symbolic Aq minor above.
        for n in (5, 8, 17):
            assert C.row_join(D**4*A).row_join(D**n*A).rank() == b
    symbolic_records.append({
        "slices": b, "marks": u, "output": b-2, "reserve": u+1,
        "arbitrary_q_minor": str(sp.factor(expected_minor)),
        "high_monomial_minor": str(minor),
        "all_pairwise_C_minors_nonzero": True,
    })


def support_vector(b, coordinates):
    alpha = sp.zeros(b, 1)
    for index, value in coordinates.items():
        alpha[index-1] = value
    return alpha


patterns = [
    (2, [({2: 1, 3: -1, 4: 1}, (4, 9, 17))], "five_triple"),
    (2, [({1: 1, 2: -1}, (4, 9))], "five_pair"),
    (3, [({1: 1, 3: -1, 5: 1, 6: 1, 7: -2}, (4, 5, 9, 17, 31))], "seven_quintuple"),
    (3, [({2: 1, 3: -1, 4: 1}, (4, 9, 17)),
         ({6: 1, 7: -1}, (4, 9))], "seven_three_plus_two"),
    (3, [({1: 1, 2: -1}, (4, 9)),
         ({6: 1, 7: -1}, (4, 9))], "seven_two_plus_two"),
]
literal_records = []
for u, groups, name in patterns:
    b, nodes, D, X, v, w, C, H, A = chain(u)
    sources = []
    for coordinates, exponents in groups:
        alpha = support_vector(b, coordinates)
        assert X*alpha == sp.zeros(u, 1)
        assert len(set(exponents)) == len(exponents)
        sources.extend(D**n*alpha for n in exponents)
    G = sp.Matrix.hstack(*sources)
    count = G.cols
    quotient_rank = C.row_join(G).rank()-2
    assert quotient_rank == count
    # Actual inhomogeneous rows for g=D^3P, retaining the shift by three.
    Q = sp.zeros(2*u, count).col_join(X*D**(-3)*G).col_join(X*D**(-1)*G)
    actual_rank = H.row_join(Q).rank()
    assert actual_rank == b+count
    literal_records.append({
        "pattern": name, "columns": count,
        "residual_rank": quotient_rank, "actual_augmented_rank": actual_rank,
    })

partitions_five = {(5,), (4, 1), (3, 2), (3, 1, 1),
                   (2, 2, 1), (2, 1, 1, 1), (1, 1, 1, 1, 1)}
for pattern in partitions_five:
    repeated = tuple(size for size in pattern if size >= 2)
    assert len(repeated) <= 1 or repeated in {(3, 2), (2, 2)}

report = {
    "status": "PASS",
    "scope": "Exact symbolic identities and literal augmented-matrix transcription controls; arbitrary exponent conclusions follow from NU1_CHAIN_RECEIVERS.md.",
    "proof_sha256": sha256((HERE/"NU1_CHAIN_RECEIVERS.md").read_bytes()).hexdigest(),
    "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    "symbolic_chains": symbolic_records,
    "literal_cases": literal_records,
    "five_cell_partition_count": len(partitions_five),
    "seven_equal_exponent_output_rank": 4,
}
(HERE/"NU1_CHAIN_CHECKS.json").write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps(report, indent=2))
