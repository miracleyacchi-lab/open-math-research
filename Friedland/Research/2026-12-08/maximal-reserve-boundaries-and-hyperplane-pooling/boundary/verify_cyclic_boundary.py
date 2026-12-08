"""Exact finite base certificates for the new cyclic-node boundary detector.

Not an infinite extrapolation: the paper dimension proof covers u>=4.
Finite u=1,2,3 are tested at a primitive a-th root over F_p, with X rows
annihilating 1 and, for the two-index ideal, t^(gamma-1).  The same formulas
define rational functions on the characteristic-zero cyclotomic field.
"""
import json
import random
from pathlib import Path

HERE = Path(__file__).resolve().parent


def determinant(matrix, prime):
    a = [list(row) for row in matrix]
    value = 1
    for col in range(len(a)):
        pivot = next((r for r in range(col, len(a)) if a[r][col] % prime), None)
        if pivot is None:
            return 0
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            value = -value
        p = a[col][col] % prime
        value = value * p % prime
        inv = pow(p, -1, prime)
        for r in range(col + 1, len(a)):
            factor = a[r][col] * inv % prime
            if factor:
                for c in range(col, len(a)):
                    a[r][c] = (a[r][c] - factor * a[col][c]) % prime
    return value % prime


def primitive_root_of_order(order, prime):
    for z in range(2, prime):
        if pow(z, order, prime) == 1 and all(
            pow(z, j, prime) != 1 for j in range(1, order)
        ):
            return z
    raise ValueError("no required root")


def make_rows(a, k, e, nodes, two_indices, prime, rng):
    rows = []
    for _ in range(k):
        if not two_indices:
            known = [rng.randrange(prime) for _ in range(a - 1)]
            row = known + [-sum(known) % prime]
        else:
            known = [rng.randrange(prime) for _ in range(a - 2)]
            v, w = pow(nodes[-2], e, prime), pow(nodes[-1], e, prime)
            c0 = -sum(known) % prime
            c1 = -sum(x * pow(t, e, prime) for x, t in zip(known, nodes)) % prime
            last_but_one = (c1 - w * c0) * pow(v - w, -1, prime) % prime
            row = known + [last_but_one, (c0 - last_but_one) % prime]
        assert sum(row) % prime == 0
        if two_indices:
            assert sum(x * pow(t, e, prime) for x, t in zip(row, nodes)) % prime == 0
        rows.append(row)
    return rows


def augmented(rows, nodes, s, gamma, prime):
    # Unknown w in a first slices and polynomial P in modes s..s+gamma-1.
    # The last column is also Q_s(t^(gamma-1)) in the two-index certificate.
    out = []
    for block, w_shift in enumerate((3, 4, 0, 2)):
        for row in rows:
            left = [x * pow(t, w_shift, prime) % prime for x, t in zip(row, nodes)]
            right = [
                0 if block < 2 else sum(
                    x * pow(t, s + d + w_shift, prime) for x, t in zip(row, nodes)
                ) % prime
                for d in range(gamma)
            ]
            out.append(left + right)
    return out


def main():
    records = []
    for u, prime in ((1, 1009), (2, 103), (3, 101)):
        a, s, gamma, k = 8 * u + 1, 4 * u, 4 * u - 1, 3 * u
        zeta = primitive_root_of_order(a, prime)
        nodes = [pow(zeta, i, prime) for i in range(a)]
        assert len(set(nodes)) == a and len({t * t % prime for t in nodes}) == a
        for two_indices in (False, True):
            seed = 2026120800 + 10 * u + int(two_indices)
            rng = random.Random(seed)
            for attempt in range(1, 101):
                rows = make_rows(a, k, gamma - 1, nodes, two_indices, prime, rng)
                matrix = augmented(rows, nodes, s, gamma, prime)
                det = determinant(matrix, prime)
                if det:
                    break
            else:
                raise AssertionError((u, two_indices, "no witness"))
            records.append({
                "u": u, "a": a, "s": s, "gamma": gamma, "k": k,
                "prime": prime, "zeta": zeta, "nodes": nodes,
                "two_indices": two_indices, "seed": seed, "attempt": attempt,
                "matrix_size": len(matrix), "determinant_mod_p": det,
                "X": rows,
                "rational_lift": "Use the displayed first a-1 (a-2) integer entries and solve the last one (two) annihilator equations at complex primitive zeta.",
            })
    result = {"status": "PASS", "method": "exact modular determinant", "records": records}
    (HERE / "CYCLIC_BOUNDARY_BASE_CERTIFICATES.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "certificates": len(records), "summary": [
        {k: r[k] for k in ("u", "two_indices", "prime", "attempt", "determinant_mod_p")}
        for r in records
    ]}, indent=2))


if __name__ == "__main__":
    main()
