"""Exact symbolic controls for the all-exponent coupled ten-block theorem.

The uniform proof is TEN_LOCAL_COLUMN_THEOREM.md. The finite determinants
at the end check transcription; they do not establish the universal claim.
"""
from pathlib import Path
import hashlib
import itertools
import json

import sympy as S

HERE = Path(__file__).resolve().parent
z = S.symbols("z", positive=True)
H5 = S.Matrix([[1, 1, 1, 0, 0], [0, 0, 1, 1, 1]])
p = S.Matrix([1, -S.Rational(3, 2), S.Rational(1, 2),
              -S.Rational(3, 4), S.Rational(1, 4)])
q = S.Matrix([1, -S.Rational(5, 4), S.Rational(1, 4),
              -S.Rational(5, 16), S.Rational(1, 16)])
D5 = S.diag(*[2**i for i in range(1, 6)])
C5 = p.row_join(D5**3 * q)
H0 = S.diag(H5, H5)
D = S.diag(*[2**i for i in range(1, 11)])
eta = S.Matrix([[1, 0, 0, 0, 0, 1, 0, 0, 0, 0]])
G = H0.col_join(eta)
# Construct the actual columns in their four-column, disjoint-block order.
C = S.zeros(10, 4)
C[:5, :2] = C5
C[5:, 2] = p
C[5:, 3] = 2**15 * D5**3 * q
assert H0.rank() == 4 and G.rank() == 5 and C.rank() == 4
assert H5 * p == H5 * D5 * p == S.zeros(2, 1)
assert H5 * q == H5 * D5**2 * q == S.zeros(2, 1)

ratios = [S.factor(C5[i, 1] / C5[i, 0]) for i in range(5)]
assert ratios == [8, S.Rational(160, 3), 256, S.Rational(5120, 3), 8192]
minor_pairs = {
    f"{i + 1},{j + 1}": str(C5.extract([i, j], [0, 1]).det())
    for i, j in itertools.combinations(range(5), 2)
}
assert all(S.Rational(v) != 0 for v in minor_pairs.values())
monomial_det = S.factor(
    (H5 * S.diag(*[z**(-i) for i in range(1, 6)]) * C5).det()
)
expected_det = 62 * (z - 8) * (z - 2) * (z - 1) * (2 * z - 1) / z**8
assert S.cancel(monomial_det - expected_det) == 0
assert all(f.subs(z, 16) > 0 for f in (z - 8, z - 2, z - 1, 2 * z - 1))

kr = S.Matrix([1, -(z + 1) / z, 1 / z,
               -(z + 1) / z**2, 1 / z**2])
Dz5 = S.diag(*[z**i for i in range(1, 6)])
assert (H5 * kr).applyfunc(S.cancel) == S.zeros(2, 1)
assert (H5 * Dz5 * kr).applyfunc(S.cancel) == S.zeros(2, 1)
four_row_minor = S.factor(H5.col_join(H5 * Dz5)[:, :4].det())
assert four_row_minor == -z**4 * (z - 1)**2
K = S.zeros(10, 2)
K[:5, 0] = kr
K[5:, 1] = kr
Dz = S.diag(*[z**i for i in range(1, 11)])
assert (H0 * K).applyfunc(S.cancel) == S.zeros(4, 2)
assert (H0 * Dz * K).applyfunc(S.cancel) == S.zeros(4, 2)
coupling = (eta.col_join(eta * Dz) * K).applyfunc(S.cancel)
assert coupling == S.Matrix([[1, 1], [z, z**6]])
assert S.factor(coupling.det()) == z * (z - 1) * (z**4 + z**3 + z**2 + z + 1)


def vector(entries):
    out = S.zeros(10, 1)
    for i, value in entries.items():
        out[i - 1] = value
    assert G * out == S.zeros(5, 1)
    return out


vectors = {
    "one_group_six": vector({1: 1, 3: -1, 4: 1, 6: -1, 8: 1, 9: -1}),
    "pair_left": vector({4: 1, 5: -1}),
    "pair_right": vector({9: 1, 10: -1}),
    "triple_left": vector({2: 1, 3: -1, 4: 1}),
    "triple_right": vector({7: 1, 8: -1, 9: 1}),
    "four_plus_two": vector({1: 1, 3: -1, 4: 1, 6: -1, 7: 1}),
    "central_pair": vector({1: 1, 2: -1, 6: -1, 7: 1}),
}
direct_patterns = {
    "one_group_six": ["one_group_six"],
    "2,2": ["pair_left", "pair_right"],
    "3,2": ["triple_left", "pair_right"],
    "3,3": ["triple_left", "triple_right"],
}
support_controls = []
for name, names in direct_patterns.items():
    supports = [[i for i in range(10) if vectors[n][i] != 0] for n in names]
    assert len(set(sum(supports, []))) == sum(len(s) for s in supports)
    used = set(sum(supports, []))
    complement = [i for i in range(10) if i not in used]
    left = [i for i in complement if i < 5][:2]
    right = [i for i in complement if i >= 5][:2]
    assert len(left) == len(right) == 2
    minor = C.extract(left + right, range(4)).det()
    assert minor != 0
    support_controls.append({
        "pattern": name,
        "supports": [[i + 1 for i in s] for s in supports],
        "complementary_minor_rows": [i + 1 for i in left + right],
        "complementary_minor": str(minor),
    })

ell5 = S.Matrix([[38, 31, 17, 0, 0]])
assert ell5 * C5 == S.zeros(1, 2)
ell = S.diag(ell5, ell5)
assert ell * C == S.zeros(2, 4)
four_response = S.factor((ell * Dz * vectors["four_plus_two"])[1])
assert four_response == z**6 * (31 * z - 38)
central_response = (ell * Dz * vectors["central_pair"]).applyfunc(S.factor)
f = z * (31 * z - 38)
assert central_response == S.Matrix([-f, z**5 * f])
assert S.Rational(2**4) > S.Rational(38, 31)


def partitions(total, largest=None):
    if total == 0:
        yield ()
        return
    if largest is None:
        largest = total
    for head in range(min(total, largest), 0, -1):
        for rest in partitions(total - head, head):
            yield (head,) + rest


parts = list(partitions(6))
assert len(parts) == 11
multi_repeated = {tuple(i for i in ptn if i > 1) for ptn in parts}
multi_repeated = {p for p in multi_repeated if len(p) >= 2}
assert multi_repeated == {(2, 2), (3, 2), (3, 3), (4, 2), (2, 2, 2)}

samples = [
    ("one_group_six", [("one_group_six", [4, 5, 6, 7, 8, 9])]),
    ("4,2", [("four_plus_two", [4, 5, 8, 13]), ("pair_right", [4, 13])]),
    ("3,3", [("triple_left", [4, 8, 11]), ("triple_right", [4, 8, 11])]),
    ("2,2,2", [("pair_left", [4, 9]), ("pair_right", [4, 9]),
              ("central_pair", [4, 9])]),
]
sample_controls = []
for name, groups in samples:
    columns = [D**n * vectors[key] for key, exponents in groups for n in exponents]
    determinant = C.row_join(S.Matrix.hstack(*columns)).det()
    assert determinant != 0
    sample_controls.append({
        "pattern": name, "groups": groups,
        "actual_augmented_rational_determinant": str(determinant),
    })

# A separate six-singleton control uses five columns in E_4 and one in E_5.
W = S.Matrix.hstack(*G.nullspace())
assert W.shape == (10, 5)
first_five = D**4 * W
singletons = []
for j in range(5):
    determinant = C.row_join(first_five).row_join(D**5 * W[:, j]).det()
    if determinant:
        singletons.append({
            "exponents": [4, 4, 4, 4, 4, 5],
            "last_basis_index": j,
            "actual_augmented_rational_determinant": str(determinant),
        })
assert singletons

report = {
    "status": "PASS",
    "field": "Q for symbolic identities; C for the stated local theorem",
    "uniform_exponent_range": "all integers n >= 4",
    "monomial_injection_determinant": str(monomial_det),
    "local_ratio_list": [str(x) for x in ratios],
    "all_two_row_C5_minors": minor_pairs,
    "arbitrary_difference_kernel": [str(x) for x in kr],
    "arbitrary_difference_four_row_minor": str(four_row_minor),
    "two_chain_coupling_determinant": str(S.factor(coupling.det())),
    "support_controls": support_controls,
    "quotient_row": [38, 31, 17, 0, 0],
    "four_plus_two_quotient_function": str(four_response),
    "central_pair_quotient_function": [str(x) for x in central_response],
    "partitions_of_six": parts,
    "multi_repeated_patterns": sorted(multi_repeated),
    "finite_exact_transcription_controls": sample_controls,
    "six_singleton_transcription_controls": singletons,
    "proof_sha256": hashlib.sha256((HERE / "TEN_LOCAL_COLUMN_THEOREM.md").read_bytes()).hexdigest(),
    "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "scope": (
        "The uniform theorem follows from the paper's factorizations, "
        "positive-node root argument and Zariski-open intersection. "
        "Sample determinants only check transcription. Global assignment "
        "and actual shared-factor assembly are separate obligations."
    ),
}
(HERE / "TEN_LOCAL_CHECKS.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({
    "status": report["status"], "partitions": len(parts),
    "multi_repeated_patterns": len(multi_repeated),
    "uniform_exponent_range": report["uniform_exponent_range"],
    "finite_exact_controls": len(sample_controls) + len(singletons),
}, indent=2))
