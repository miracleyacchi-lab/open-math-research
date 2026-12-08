"""Three sparse integer actual cross-tile certificates.

Columns are literal rank-one C arms, B arms, and A-only probes, with
no quotient or expected-rank formula substituted into the matrix.
Exact full determinants certify all column prefixes; the script also
computes each prefix rank directly over Q.
"""
from pathlib import Path
import hashlib
import json
import sympy as sp
from sympy.polys.matrices import DomainMatrix


def unit(dimension, index):
    return [int(i == index) for i in range(dimension)]


def tensor(a, b, c):
    return [ai * bj * ck for ai in a for bj in b for ck in c]


def configuration(b, c):
    assert (b, c) in ((3, 3), (3, 2), (2, 2))
    A = [unit(3, i) for i in range(3)]
    if b == 3:
        P = [{"A": A[i], "B": unit(3, i)} for i in range(3)]
    else:
        P = [{"A": A[0], "B": [1, 0]},
             {"A": A[1], "B": [0, 1]},
             {"A": A[2], "B": [1, 1]}]
    first = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
    second = [unit(3, i) for i in range(3)] if c == 3 else [[1, 0], [0, 1], [1, 1]]
    Q = [{"A": first[i], "C": second[i]} for i in range(3)]
    probes = ({
        (3, 3): [{"B": [1, 1, 0], "C": [1, 1, 0]},
                 {"B": [0, 1, 1], "C": [0, 1, 1]},
                 {"B": [1, 0, 1], "C": [1, 0, 1]}],
        (3, 2): [{"B": [1, 1, 1], "C": [1, 2]}],
        (2, 2): [],
    })[(b, c)]
    return {"dimensions_A_B_C": [3, b, c], "P_pairs": P, "Q_pairs": Q,
            "A_only_probes": probes, "coefficient_selection": "Explicit hand construction; no seed or search."}


def exact_rank(matrix):
    return len(DomainMatrix.from_Matrix(matrix).rref_den()[2]) if matrix.cols else 0


def verify_one(b, c):
    cfg = configuration(b, c)
    columns, labels, stages = [], [], []
    for i, pair in enumerate(cfg["P_pairs"]):
        for j in range(c):
            columns.append(tensor(pair["A"], pair["B"], unit(c, j)))
            labels.append({"type": "C_arm", "P_index": i, "C_direction": j})
        stages.append((f"P_{i + 1}", len(columns)))
    for i, pair in enumerate(cfg["Q_pairs"]):
        for j in range(b):
            columns.append(tensor(pair["A"], unit(b, j), pair["C"]))
            labels.append({"type": "B_arm", "Q_index": i, "B_direction": j})
        stages.append((f"Q_{i + 1}", len(columns)))
    arm_columns = len(columns)
    for i, probe in enumerate(cfg["A_only_probes"]):
        for j in range(3):
            columns.append(tensor(unit(3, j), probe["B"], probe["C"]))
            labels.append({"type": "A_probe", "probe_index": i, "A_direction": j})
        stages.append((f"probe_{i + 1}", len(columns)))
    matrix = sp.Matrix(columns).T
    assert matrix.shape == (3 * b * c, 3 * b * c)
    determinant = matrix.det(method="bareiss")
    assert determinant != 0
    prefixes = [exact_rank(matrix[:, :length]) for length in range(matrix.cols + 1)]
    assert prefixes == list(range(matrix.cols + 1))
    probe_prefixes = [{"number_of_A_probes": e,
                       "column_count": arm_columns + 3 * e,
                       "exact_rank": prefixes[arm_columns + 3 * e],
                       "corank": matrix.rows - prefixes[arm_columns + 3 * e]}
                      for e in range(len(cfg["A_only_probes"]) + 1)]
    raw = [[int(z) for z in row] for row in matrix.tolist()]
    encoded = json.dumps(raw, separators=(",", ":")).encode()
    return {"status": "PASS", "configuration": cfg,
            "basis_order": "lexicographic (A_index,B_index,C_index), zero-based",
            "column_order": "P then Q then probes, each varying its free factor in coordinate order",
            "raw_shape": list(matrix.shape), "raw_matrix": raw,
            "raw_matrix_sha256": hashlib.sha256(encoded).hexdigest(),
            "exact_full_determinant": str(determinant),
            "exact_full_rank": prefixes[-1], "all_column_prefix_ranks": prefixes,
            "family_prefixes": [{"last_family": label, "column_count": length,
                                  "exact_rank": prefixes[length]} for label, length in stages],
            "probe_prefixes": probe_prefixes, "column_labels": labels}


def main():
    cases = [verify_one(*shape) for shape in ((3, 3), (3, 2), (2, 2))]
    result = {"status": "PASS", "field": "Q", "sympy_version": sp.__version__,
              "cases": cases,
              "scope": "Three hand-constructed actual cross certificates, including every prefix. These are focused base controls, not a claim of discovery or a parameter scan."}
    Path(__file__).with_name("CROSS_VERIFICATION.json").write_text(json.dumps(result, indent=2) + "\n")
    for case in cases:
        print(f"{case['configuration']['dimensions_A_B_C']}: determinant "
              f"{case['exact_full_determinant']}, probe-prefix ranks "
              f"{[r['exact_rank'] for r in case['probe_prefixes']]}")


if __name__ == "__main__":
    main()
