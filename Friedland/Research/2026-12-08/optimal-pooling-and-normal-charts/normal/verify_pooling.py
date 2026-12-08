"""Deterministic checks of the actual projected-normal pooling witness.

Rebuild the literal product equations and solve their normalized derivative.
Compare the resulting entire matrix against the independently specified
slot matrix. Rational controls are included; finite fields are additional
checks, not the proof of the universal statement.
"""
from itertools import product
from math import gcd
from pathlib import Path
import json
import numpy as np
import sympy as sp
from verify import rank, inverse


def configuration(q, p, w, k, prime=None):
    assert q >= w >= 2 and p >= 1 and k >= 1
    assert q - gcd(q, w) <= w * (w - 2)
    expected = min(w * k, q * p)
    def red(z):
        return z % prime if prime else sp.Rational(z)
    def div(a, b):
        return a * pow(int(b), -1, prime) % prime if prime else sp.Rational(a, b)
    ell, nodes = [], []
    node = 1
    while len(ell) < q:
        vector = [red(node ** i) for i in range(w)]
        if all(vector) and red(sum(vector)) != 0:
            ell.append(vector)
            nodes.append(node)
        node += 1
    slots = [sorted({h // w for h in range(j * q, min((j + 1) * q, expected))})
             for j in range(p)]
    assert all(len(z) <= w - 1 for z in slots)
    root_lifts = [[[0 for _ in range(k)] for _ in range(w)] for _ in range(p)]
    for j, selected in enumerate(slots):
        for i, slot in enumerate(selected):
            root_lifts[j][i][slot] = 1
            root_lifts[j][len(selected)][slot] = -1
    m = [[[0 for _ in range(w)] for _ in range(p)] for _ in range(q)]
    for h in range(expected):
        j, a = divmod(h, q)
        slot = h // w
        local = slots[j].index(slot)
        offset = div(ell[a][local], red(sum(ell[a])))
        coeff = [red((1 if i == local else 0) - offset) for i in range(w)]
        m[a][j] = [red(ell[a][i] * coeff[i]) for i in range(w)]
        assert red(sum(m[a][j])) == 0
        for s in range(k):
            assert red(sum(coeff[i] * root_lifts[j][i][s] for i in range(w))) == (s == slot)
    d = p + q
    normals = [[[0 for _ in range(w)] for _ in range(d)] for _ in range(q)]
    for a in range(q):
        normals[a][a] = list(ell[a])
        for j in range(p):
            normals[a][q + j] = [red(-z) for z in m[a][j]]
    x, v, lifts = [], [], []
    for a, i in product(range(q), range(1, w)):
        first = [0] * d
        first[a] = 1
        second = [0] * w
        second[i] = 1
        second[0] = red(-div(ell[a][i], ell[a][0]))
        x.append(first); v.append(second); lifts.append([0] * k)
    for j, i in product(range(p), range(w)):
        first = [0] * d
        first[q + j] = 1
        for a in range(q):
            first[a] = div(m[a][j][i], ell[a][i])
        second = [0] * w
        second[i] = 1
        x.append(first); v.append(second); lifts.append(root_lifts[j][i])
    predicted = [[0 for _ in range(w * k)] for _ in range(q * p)]
    for h in range(expected):
        j, a = divmod(h, q)
        for s in range(w):
            predicted[a * p + j][s * k + h // w] = ell[a][s]
    return x, v, lifts, normals, predicted, slots, nodes


def finite_control(q, p, w, k, prime):
    x, v, lifts, normals, predicted, slots, nodes = configuration(q, p, w, k, prime)
    x, v, lifts, normals, predicted = [
        np.array(z, dtype=np.int64) % prime for z in (x, v, lifts, normals, predicted)]
    d, t = q + p, (q + p) * w - q
    products = (x[:, :, None] * v[:, None, :]).reshape(t, d * w) % prime
    assert rank(products, prime) == t
    assert not np.any(products @ normals.reshape(q, -1).T % prime)
    evaluations = normals.sum(axis=2) % prime
    assert rank(evaluations, prime) == q and not np.any(evaluations[:, q:])
    normalization = np.zeros((q, d * w), dtype=np.int64)
    for a in range(q):
        normalization[a, a * w:(a + 1) * w] = 1
    square_inverse = inverse(np.vstack((products, normalization)), prime)
    contractions = np.einsum("adw,td->taw", normals, x) % prime
    rhs = (contractions[:, :, :, None] * lifts[:, None, None, :]).reshape(t, q * w * k) % prime
    derivatives = square_inverse @ np.vstack((rhs, np.zeros((q, q * w * k), dtype=np.int64))) % prime
    derivatives = derivatives.reshape(d, w, q, w, k)
    raw = derivatives[q:].sum(axis=1).transpose(1, 0, 2, 3).reshape(q * p, w * k) % prime
    assert np.array_equal(raw, predicted), (q, p, w, k, prime, "raw entrywise mismatch")
    observed = rank(raw, prime)
    assert observed == min(w * k, q * p)
    return {"w": w, "q": q, "p": p, "k": k, "prime": prime,
            "product_rank": t, "differential_rank": observed,
            "root_slot_dimensions": [len(s) for s in slots], "nodes": nodes}


def rational_control(q, p, w, k):
    x, v, lifts, normals, predicted, slots, nodes = configuration(q, p, w, k)
    d, t = q + p, (q + p) * w - q
    products = sp.Matrix([[x[h][a] * v[h][i]
                           for a, i in product(range(d), range(w))]
                          for h in range(t)])
    normal_matrix = sp.Matrix([[normals[a][b][i]
                                for b, i in product(range(d), range(w))]
                               for a in range(q)])
    assert products * normal_matrix.T == sp.zeros(t, q)
    normalization = sp.zeros(q, d * w)
    for a, i in product(range(q), range(w)):
        normalization[a, a * w + i] = 1
    square = products.col_join(normalization)
    # The square matrix is nonsingular exactly when the t product equations
    # and q chart normalization equations are independent.
    square_inverse = square.inv()
    rhs = sp.zeros(d * w, q * w * k)
    for h, a, s, slot in product(range(t), range(q), range(w), range(k)):
        rhs[h, (a * w + s) * k + slot] = (
            sum(normals[a][b][s] * x[h][b] for b in range(d)) * lifts[h][slot])
    derivative = square_inverse * rhs
    raw = sp.zeros(q * p, w * k)
    for a, j, s, slot in product(range(q), range(p), range(w), range(k)):
        raw[a * p + j, s * k + slot] = sum(
            derivative[(q + j) * w + i, (a * w + s) * k + slot]
            for i in range(w))
    assert raw == sp.Matrix(predicted), (q, p, w, k, "rational entrywise mismatch")
    observed = raw.rank()
    assert observed == min(w * k, q * p)
    return {"w": w, "q": q, "p": p, "k": k, "field": "Q",
            "product_rank": t, "differential_rank": observed,
            "root_slot_dimensions": [len(s) for s in slots], "nodes": nodes}


if __name__ == "__main__":
    cases = []
    for w, q, p in ((3, 3, 4), (3, 4, 3), (3, 6, 3),
                    (4, 7, 4), (4, 9, 4), (4, 10, 4),
                    (4, 12, 4), (5, 16, 5), (5, 20, 5),
                    (6, 26, 3), (6, 27, 3), (6, 30, 3)):
        threshold = (p * q + w - 1) // w
        for k in sorted({1, max(1, threshold - 1), threshold, threshold + 1}):
            cases.append((q, p, w, k))
    finite = [finite_control(*case, prime) for prime in (1009, 1013) for case in cases]
    print(f"PASS: {len(finite)} deterministic finite-field raw systems", flush=True)
    rational = [rational_control(*case) for case in ((4, 3, 3, 4), (6, 3, 3, 5), (6, 3, 3, 6), (9, 4, 4, 9))]
    print(f"PASS: {len(rational)} exact rational raw systems", flush=True)
    result = {"status": "PASS", "finite_field_controls": finite,
              "rational_controls": rational,
              "theorem": "q >= w >= 2 and q - gcd(q,w) <= w(w-2) imply I = min(kw,pq)",
              "scope": "Deterministic raw controls of the universal argument; no Lean verification."}
    Path(__file__).with_name("verification_pooling.json").write_text(json.dumps(result, indent=2) + "\n")
