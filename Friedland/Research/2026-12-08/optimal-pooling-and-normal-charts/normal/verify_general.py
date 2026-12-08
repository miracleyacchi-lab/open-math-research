"""Literal controls for the general disjoint lift-block construction."""
from itertools import product
from pathlib import Path
import json
import numpy as np
from verify import rank, inverse


def allocation(q, p, w, k):
    dims = [0] * p
    remaining = k
    gains = [(min(q, w * (u + 1)) - min(q, w * u), j, u)
             for j in range(p) for u in range(w - 1)]
    for gain, j, u in sorted(gains, key=lambda x: (-x[0], x[2], x[1])):
        if remaining == 0 or gain == 0:
            break
        assert dims[j] == u
        dims[j] += 1
        remaining -= 1
    expected = sum(min(q, w * u) for u in dims)
    cap = min(q, w * (w - 1))
    a, rho = divmod(cap, w)
    closed = w * min(k, p * a) + rho * min(p, max(0, k - p * a))
    assert expected == closed
    return dims, expected


def verify_one(q, p, w, k, prime, seed=82169):
    dims, expected = allocation(q, p, w, k)
    rng = np.random.default_rng(seed + q * 1000 + p * 100 + w * 10 + k)
    d = q + p
    ba = np.eye(d, dtype=np.int64)
    bw = np.eye(w, dtype=np.int64)
    root = np.ones(w, dtype=np.int64)
    ell = rng.integers(1, prime, (q, w))
    while np.any(ell.sum(axis=1) % prime == 0):
        ell = rng.integers(1, prime, (q, w))
    m = rng.integers(0, prime, (q, p, w))
    m[:, :, -1] = -m[:, :, :-1].sum(axis=2) % prime
    normals = np.zeros((q, d, w), dtype=np.int64)
    for a in range(q):
        normals[a, a] = ell[a]
        normals[a, q:] = -m[a]
    normals %= prime
    n = np.array([
        [(bw[s + 1] - ell[a, s + 1] * pow(int(ell[a, 0]), -1, prime) * bw[0]) % prime
         for s in range(w - 1)] for a in range(q)
    ])
    root_lifts = np.zeros((p, w, k), dtype=np.int64)
    offset = 0
    for j, u in enumerate(dims):
        for i, h in product(range(w), range(u)):
            root_lifts[j, i, offset + h] = pow(i + 1, h, prime)
        # Verify the only general-position premise of the spanning proof.
        for omitted in range(w):
            assert rank(np.delete(root_lifts[j, :, offset:offset + u], omitted, axis=0), prime) == u
        offset += u
    x, v, lifts = [], [], []
    for a, s in product(range(q), range(w - 1)):
        x.append(ba[a]); v.append(n[a, s]); lifts.append(np.zeros(k, dtype=np.int64))
    for j, i in product(range(p), range(w)):
        vec = ba[q + j].copy()
        for a in range(q):
            vec[a] = m[a, j, i] * pow(int(ell[a, i]), -1, prime) % prime
        x.append(vec); v.append(bw[i]); lifts.append(root_lifts[j, i])
    x, v, lifts = map(lambda z: np.array(z, dtype=np.int64) % prime, (x, v, lifts))
    t = d * w - q
    products = (x[:, :, None] * v[:, None, :]).reshape(t, d * w) % prime
    assert rank(products, prime) == t
    assert not np.any(products @ normals.reshape(q, -1).T % prime)
    evaluation = np.einsum("adw,w->ad", normals, root) % prime
    assert rank(evaluation, prime) == q and not np.any(evaluation[:, q:])
    normalization = np.array([np.outer(ba[a], root).ravel() for a in range(q)])
    square_inverse = inverse(np.vstack((products, normalization)), prime)
    contractions = np.einsum("adw,td->taw", normals, x) % prime
    rhs = (contractions[:, :, :, None] * lifts[:, None, None, :]).reshape(t, q * w * k) % prime
    derivatives = (square_inverse @ np.vstack((rhs, np.zeros((q, q * w * k), dtype=np.int64))) % prime)
    derivatives = derivatives.reshape(d, w, q, w, k)
    raw = np.einsum("v,pvail->apil", root, derivatives[q:]) % prime
    predicted = np.zeros((q, p, w, k), dtype=np.int64)
    for a, j in product(range(q), range(p)):
        ncoeff = np.array([m[a, j, i] * pow(int(ell[a, i]), -1, prime) % prime for i in range(w)])
        first = ncoeff @ root_lifts[j] % prime
        b = root_lifts[j].sum(axis=0) % prime
        predicted[a, j] = (np.outer(ell[a], first) - np.outer(m[a, j], b)) % prime
    assert np.array_equal(raw, predicted), (q, p, w, k, prime, "entrywise")
    got = rank(raw.reshape(q * p, w * k), prime)
    assert got == expected, (q, p, w, k, prime, got, expected)
    if q % w == 0 and q // w <= w - 1:
        assert got == min(q * p, k * w)
    return {"q": q, "p": p, "w": w, "k": k, "prime": prime,
            "coefficient_seed": seed,
            "block_dimensions": dims, "literal_product_rank": t,
            "differential_rank": got, "source_dimension": k * w,
            "target_dimension": q * p}


if __name__ == "__main__":
    cases = set()
    for w, q in ((3, 3), (3, 4), (3, 5), (3, 6), (3, 7),
                 (4, 4), (4, 6), (4, 8), (4, 10), (4, 12), (4, 14),
                 (5, 5), (5, 10), (5, 15), (5, 20)):
        for p in (2, w, w + 1):
            for k in {1, p, max(1, p * (q // w) - 1), p * (q // w), p * ((q + w - 1) // w) + 1}:
                cases.add((q, p, w, k))
    results = []
    for prime in (1009, 1013):
        for case in sorted(cases):
            results.append(verify_one(*case, prime))
        print(f"prime {prime}: {len(cases)} actual lift-block systems passed", flush=True)
    output = {"status": "PASS", "literal_derivative_systems": len(results),
              "checks": results,
              "scope": "Finite raw controls of general proof; does not establish unproved intermediate ranks."}
    Path(__file__).with_name("verification_general.json").write_text(json.dumps(output, indent=2) + "\n")
    print(f"PASS: {len(results)} actual lift-block derivative systems", flush=True)
