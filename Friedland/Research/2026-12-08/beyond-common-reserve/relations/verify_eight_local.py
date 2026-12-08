#!/usr/bin/env python3
"""Exact algebra controls for EIGHT_LOCAL_COLUMN_THEOREM.md; not a proof by sampling."""
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
R = sp.Rational
nodes = [sp.Integer(2) ** i for i in range(1, 9)]
D = sp.diag(*nodes)
H = sp.Matrix([[1, 1, 1, 0, 0, 0, 0, 0],
               [0, 0, 1, 1, 1, 0, 0, 0],
               [0, 0, 0, 0, 0, 1, 1, 1]])
G = H.col_join(sp.Matrix([[1, 0, 0, 0, 0, 1, 0, 0]]))
v5 = sp.Matrix([1, -R(3, 2), R(1, 2), -R(3, 4), R(1, 4), 0, 0, 0])
z5 = sp.Matrix([1, -R(5, 4), R(1, 4), -R(5, 16), R(1, 16), 0, 0, 0])
v3 = sp.Matrix([0, 0, 0, 0, 0, 1, -R(3, 2), R(1, 2)])
z3 = sp.Matrix([0, 0, 0, 0, 0, 1, -R(5, 4), R(1, 4)])
C = sp.Matrix.hstack(v5, D ** 3 * z5, v3, D ** 3 * z3)
Q = sp.Matrix.hstack(*C.T.nullspace()).T
assert H.rank() == 3 and G.rank() == 4 and C.rank() == 4 and Q.rank() == 4
assert Q * C == sp.zeros(4, 4)

alpha4 = sp.Matrix([1, 0, -1, 1, 0, -1, 1, 0])
alpha22 = sp.Matrix([1, -1, 0, 0, 0, -1, 1, 0])
beta = sp.Matrix([0, 0, 0, 1, -1, 0, 0, 0])
alpha3 = sp.Matrix([0, -1, 1, -1, 0, 0, 0, 0])
for alpha in (alpha4, alpha22, beta, alpha3):
    assert G * alpha == sp.zeros(4, 1)

# Exact complementary minors and quotient functionals used in the proof.
C5 = C[:5, :2]
assert C5.extract([1, 4], [0, 1]).det() == -3052
assert C5.extract([0, 4], [0, 1]).det() == 2046
low = sp.Matrix([[38, 31, 17, 0, 0]])
high = sp.Matrix([[38, 31, 17]])
assert low * C5 == sp.zeros(1, 2)
assert high * C[5:, 2:] == sp.zeros(1, 2)

# Symbolic n is encoded by x=2^(-n) for the homogeneous test, and y=2^n
# for the source response. Thus these equalities are not finite-n tests.
x, y = sp.symbols("x y", positive=True)
five_minor = (H[:2, :5] * sp.diag(*[x ** i for i in range(1, 6)]) * C5).det()
assert sp.expand(five_minor - 62 * x ** 4 * (x-2) * (x-1) * (2*x-1) * (8*x-1)) == 0
# Remove the nonzero factors T^(-n), T^(3-n) from the two columns.
normalized = sp.Matrix([[1 - R(3, 2) * x + R(1, 2) * x ** 2,
                         1 - 10 * x + 16 * x ** 2], [1, 1]])
assert sp.expand(normalized.det() - x * (17 - 31 * x) / 2) == 0
Dn = sp.diag(*[y ** i for i in range(1, 9)])
f = 31 * y ** 2 - 38 * y
assert sp.expand((low * (Dn * alpha22)[:5, :])[0] + f) == 0
assert sp.expand((high * (Dn * alpha22)[5:, :])[0] - y ** 5 * f) == 0
assert sp.expand((high * (Dn * alpha4)[5:, :])[0] - (31 * y ** 7 - 38 * y ** 6)) == 0

single_exponents = list(range(4, 13)) + [64, 131, 132]
for n in single_exponents:
    assert (G * D ** (-n) * C).det() != 0
for r in [-7, -2, -1, 1, 2, 7]:
    assert G.col_join(G * D ** r).det() != 0

sample_exponents = range(4, 10)
counts = {"four_same_first": 0, "three_same_first": 0, "two_plus_two": 0}
for exps in itertools.combinations(sample_exponents, 4):
    assert sp.Matrix.hstack(*[Q * D ** n * alpha4 for n in exps]).det() != 0
    counts["four_same_first"] += 1
for exps in itertools.combinations(sample_exponents, 3):
    assert sp.Matrix.hstack(*[Q * D ** n * alpha3 for n in exps]).rank() == 3
    counts["three_same_first"] += 1
for e1 in itertools.combinations(sample_exponents, 2):
    for e2 in itertools.combinations(sample_exponents, 2):
        columns = [Q * D ** n * alpha22 for n in e1] + [Q * D ** n * beta for n in e2]
        assert sp.Matrix.hstack(*columns).det() != 0
        counts["two_plus_two"] += 1

report = {
    "status": "PASS",
    "scope": "Exact identities and finite controls supplement the all-exponent paper proof.",
    "paper_sha256": hashlib.sha256((HERE / "EIGHT_LOCAL_COLUMN_THEOREM.md").read_bytes()).hexdigest(),
    "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "symbolic_checks": ["five_chain_inverse_minor", "three_chain_inverse_minor", "two_pair_response_factorization", "four_column_response"],
    "homogeneous_test_exponents": single_exponents,
    "nonzero_integer_pencil_tests": [-7, -2, -1, 1, 2, 7],
    "finite_pattern_controls": counts,
}
(HERE / "EIGHT_LOCAL_CHECKS.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
