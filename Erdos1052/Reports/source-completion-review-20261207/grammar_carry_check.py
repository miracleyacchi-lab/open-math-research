"""Exact diagnostic for a RELAXED integer-label family, never an H2 verifier.

The integer label 9 is composite and uses prime 3 already supplied by the
five-source root 3.  Ordinary-prime uniqueness is deliberately NOT satisfied.
"""

from functools import reduce
from operator import mul
import json


def product(values):
    return reduce(mul, values, 1)


def poly_mul(left, right):
    out = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i + j] += x * y
    return out


def poly_eval(coefficients, value):
    out = 0
    for coefficient in reversed(coefficients):
        out = out * value + coefficient
    return out


def exact_carries(coefficients, exponent):
    """Carries of P(Z)-Z^exponent-1, computed without the padding formula."""
    out = []
    previous = 0
    for j in range(exponent + 1):
        coefficient = coefficients[j] if j < len(coefficients) else 0
        coefficient -= int(j == 0) + int(j == exponent)
        numerator = previous + coefficient
        assert numerator % 2 == 0
        previous = numerator // 2
        out.append(previous)
    assert previous == 0
    return out


def verify_state(exponent, coefficients, rows, binary_roots):
    assert exponent % 4 == 0
    assert len(coefficients) - 1 == exponent - 2
    assert poly_eval(coefficients, 2) == 2**exponent + 1
    assert product(binary_roots) == 2**exponent + 1
    assert all(p > 1 and p % 2 and p % 5 for p in rows)
    incoming = {p: 0 for p in rows}
    for p, (h, w, children) in rows.items():
        assert h >= 1 and w >= 0
        assert p + 1 == 2**h * 5**w * product(children)
        for child in children:
            assert child < p
            incoming[child] += 1
    for root in binary_roots + [3]:
        incoming[root] += 1
    assert set(incoming.values()) == {1}  # INTEGER-label supply only.
    total_h = sum(row[0] for row in rows.values())
    total_w = sum(row[1] for row in rows.values())
    assert total_h == exponent and total_w == 1
    left = (2**exponent + 1) * 6 * product(p + 1 for p in rows)
    right = 2 ** (exponent + 1) * 5 * product(rows)
    assert left == right  # Relaxed product identity, not sigma* verification.
    carries = exact_carries(coefficients, exponent)
    assert carries[exponent - 2 :] == [2, 1, 0]
    return {
        "a": exponent,
        "integer_label_count": len(rows),
        "binary_H": exponent - 2,
        "binary_W": 1,
        "X": 1,
        "Y": 2,
        "P_at_1": sum(coefficients),
        "max_coefficient_abs": max(map(abs, coefficients)),
        "max_carry_abs": max(map(abs, carries)),
    }, carries


def main():
    rows = {
        3: (2, 0, []),
        9: (1, 1, []),
        17: (1, 0, [9]),
    }
    binary_roots = [17]
    exponent = 4
    coefficients = [-1, -1, 5]
    records = []
    row, _ = verify_state(exponent, coefficients, rows, binary_roots)
    records.append(row)
    for _ in range(5):
        old_n = exponent
        old_eval1 = sum(coefficients)
        old_max = max(rows)
        additions = [1 + 2**j * (2**old_n - 1) for j in range(1, old_n + 1)]
        assert additions[0] > old_max
        assert len(set(additions)) == old_n
        assert all(p % 5 == 1 and p not in rows for p in additions)
        for index, p in enumerate(additions):
            if index == 0:
                rows[p] = (old_n + 1, 0, [])
            else:
                rows[p] = (1, 0, [additions[index - 1]])
        binary_roots.append(additions[-1])
        q_coefficients = [-1] * old_n + [0] * old_n + [1]
        assert poly_eval(q_coefficients, 2) == (2 ** (3 * old_n) + 1) // (2**old_n + 1)
        coefficients = poly_mul(coefficients, q_coefficients)
        exponent *= 3
        row, carries = verify_state(exponent, coefficients, rows, binary_roots)
        assert sum(coefficients) == old_eval1 * (1 - old_n)
        assert carries[old_n - 1] == 1 - old_eval1
        row["padding_old_n"] = old_n
        row["carry_at_old_n_minus_1"] = carries[old_n - 1]
        records.append(row)
    assert 9 == 3**2 and 121 == 11**2 and 121 in rows
    print(json.dumps({
        "scope": "RELAXED_INTEGER_LABEL_CONTROL_NOT_UPN_OR_H2",
        "ordinary_prime_supply_fails": "label 9=3^2 overlaps five-source ordinary prime 3",
        "additional_composite": "label 121=11^2",
        "fixed_e": 1,
        "stages": records,
        "status": "all exact diagnostic assertions passed",
    }, indent=2))


if __name__ == "__main__":
    main()
