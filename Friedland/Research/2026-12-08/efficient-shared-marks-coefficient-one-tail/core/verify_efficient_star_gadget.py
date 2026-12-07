#!/usr/bin/env python3
"""Exact fixed certificate; the all-n argument is recorded symbolically."""
from itertools import combinations
from pathlib import Path
import json
import sympy as S

X = S.Matrix([[1, 1, 1, 0, 0], [0, 0, 1, 1, 1]])
D = S.diag(1, 2, 3, 4, 5)
H = (X * D**3).col_join(X * D**4).col_join(X).col_join(X * D**2)
L = S.Matrix.vstack(*[v.T for v in H.T.nullspace()])
V = L * S.zeros(4, 5).col_join(X).col_join(X * D**2)
A = S.Matrix([[-1, 1, 1], [1, 0, 0], [0, -1, -1], [0, 1, 0], [0, 0, 1]])
assert X.rank() == 2 and H.rank() == 5 and L.rank() == 3
assert X * A == S.zeros(2, 3) and L * H == S.zeros(3, 5)
assert V[:, :2].rank() == 2
assert V[:, [0, 2, 3]].det() == -S.Rational(63099, 10625)
assert (X.col_join(X * D)).rank() == 4
assert (X.col_join(X * D**2)).rank() == 4

terms = {}
for indices in combinations(range(5), 3):
    coefficient = S.factor(V[:, indices].det() * A[indices, :].det())
    if coefficient:
        base = int(S.prod(i + 1 for i in indices))
        terms[base] = terms.get(base, S.Integer(0)) + coefficient
expected = {8: -S.Rational(7584, 10625), 10: S.Rational(807, 680),
            12: S.Rational(63099, 10625), 15: -S.Rational(1053, 85),
            20: S.Rational(441, 85), 24: -S.Rational(55728, 2125),
            30: S.Rational(40257, 680), 40: -S.Rational(2736, 85)}
assert terms == expected
initial = {n: S.factor((V * D**n * A).det()) for n in (1, 2)}
assert initial == {1: -S.Rational(3092313, 21250),
                   2: -S.Rational(27857277, 2125)}
dominance_40_at_3 = -terms[40] * 40**3 - terms[30] * 30**3
dominance_24 = -terms[24] - terms[20] - terms[12] - terms[10]
assert dominance_40_at_3 == S.Rational(7847325, 17) > 0
assert dominance_24 == S.Rational(1182453, 85000) > 0
for alpha in (S.Matrix([-1, 1, 0, 0, 0]), S.Matrix([1, 0, -1, 1, 0])):
    assert X * alpha == S.zeros(2, 1)

def matrix_strings(matrix):
    return [[str(value) for value in row] for row in matrix.tolist()]

result = {
    "status": "PASS",
    "scope": "Exact five-slice two-mark certificate and symbolic all-n dominance",
    "X_rank": 2, "H_rank": 5, "left_kernel_rank": 3,
    "L": matrix_strings(L), "V": matrix_strings(V), "A": matrix_strings(A),
    "cauchy_binet_terms": {str(b): str(c) for b, c in terms.items()},
    "det_M_initial": {str(n): str(v) for n, v in initial.items()},
    "dominance_40_at_n3": str(dominance_40_at_3),
    "dominance_24_coefficients": str(dominance_24),
    "all_n_reason": "n=1,2 negative exactly; for n>=3, negative 40^n dominates positive 30^n, and negative 24^n dominates positive 20^n,12^n,10^n; remaining terms negative",
    "V_12_rank": 2, "V_134_determinant": str(V[:, [0, 2, 3]].det()),
    "two_stack_ranks_j1_j2": [4, 4],
}
target = Path(__file__).with_name("EFFICIENT_STAR_FIXED_CERTIFICATE.json")
target.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": result["status"], "output": str(target)}))
