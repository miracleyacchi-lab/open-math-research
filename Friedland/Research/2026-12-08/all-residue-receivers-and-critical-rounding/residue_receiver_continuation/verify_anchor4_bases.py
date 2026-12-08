"""Literal finite seeds for the proposed uniform four-own-mark C3 anchor.

The unbounded claim requires the separate B6/P9 and B3/P0 growth proof.
No seed retries. Known defective n=1,b=5 case retained as a negative control.
"""
from pathlib import Path
from random import Random
import hashlib
import json
import numpy as np

PRIMES = (1009, 1013)
CASES = [(n, h) for n in (2, 3, 4) for h in (0, 1, 2)] + [(1, 0)]

def unit(n, i):
    return [int(j == i) for j in range(n)]

def tensor(x, y, z):
    return [a*b*c for a in x for b in y for c in z]

def rref(matrix, prime):
    a = np.array(matrix, dtype=np.int64, copy=True) % prime
    row, pivots = 0, []
    for col in range(a.shape[1]):
        nz = np.flatnonzero(a[row:, col])
        if not len(nz):
            continue
        other = row + int(nz[0])
        a[[row, other]] = a[[other, row]]
        a[row] = a[row] * pow(int(a[row, col]), -1, prime) % prime
        ids = np.arange(len(a)) != row
        a[ids] = (a[ids] - a[ids, col, None] * a[row]) % prime
        pivots.append(col)
        row += 1
        if row == len(a):
            break
    return a, pivots

def determinant_mod(matrix, prime):
    a = np.array(matrix, dtype=np.int64, copy=True) % prime
    result = 1
    assert a.shape[0] == a.shape[1]
    for col in range(len(a)):
        nz = np.flatnonzero(a[col:, col])
        if not len(nz):
            return 0
        other = col + int(nz[0])
        if other != col:
            a[[col, other]] = a[[other, col]]
            result = -result
        pivot = int(a[col, col])
        result = result * pivot % prime
        factors = a[col+1:, col] * pow(pivot, -1, prime) % prime
        a[col+1:] = (a[col+1:] - factors[:, None] * a[col]) % prime
    return int(result % prime)

def digest(value):
    raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()

def configuration(n, h):
    b, c, p = 2*n+3+h, 3, 3*n-3
    D = 9*b - 4*(b+4) - 3*p
    emax = (D+2)//3
    seed_text = f"anchor4-c3-v1:20261208:n={n}:h={h}"
    seed = int.from_bytes(hashlib.sha256(seed_text.encode()).digest()[:8], "big")
    rng = Random(seed)
    def vec(d):
        return [rng.randint(1, 9) for _ in range(d)]
    return {"n": n, "h": h, "dimensions": [3, b, c],
            "C_only_count": p, "signed_corank": D, "max_E": emax,
            "seed_text": seed_text, "seed_integer": str(seed), "retries": 0,
            "own": [{"A": vec(3), "B": vec(b), "C": vec(c)} for _ in range(4)],
            "C_only": [{"A": vec(3), "B": vec(b)} for _ in range(p)],
            "A_only": [{"B": vec(b), "C": vec(c)} for _ in range(emax)],
            "is_known_negative_control": n == 1}

def columns(cfg):
    _, b, c = cfg["dimensions"]
    base, probe_blocks = [], []
    for p in cfg["own"]:
        x, y, z = p["A"], p["B"], p["C"]
        base.extend(tensor(unit(3, i), y, z) for i in range(3))
        base.extend(tensor(x, unit(b, i), z) for i in range(b))
        base.extend(tensor(x, y, unit(c, i)) for i in range(c))
    for p in cfg["C_only"]:
        base.extend(tensor(p["A"], p["B"], unit(c, i)) for i in range(c))
    for p in cfg["A_only"]:
        probe_blocks.append([tensor(unit(3, i), p["B"], p["C"]) for i in range(3)])
    return base, probe_blocks

def verify(cfg, prime):
    base, blocks = columns(cfg)
    ambient = int(np.prod(cfg["dimensions"]))
    current = list(base)
    records = []
    for e in range(cfg["max_E"]+1):
        if e:
            current.extend(blocks[e-1])
        matrix = np.array(current, dtype=np.int64).T
        _, cols = rref(matrix, prime)
        _, rows = rref(matrix[:, cols].T, prime)
        minor = matrix[np.ix_(rows, cols)]
        det = determinant_mod(minor, prime)
        assert det != 0
        expected = ambient - max(0, cfg["signed_corank"]-3*e)
        records.append({"E": e, "rank": len(cols), "expected_rank": expected,
                        "minor_rows": rows, "minor_columns": cols,
                        "minor_determinant_mod_prime": det,
                        "integer_matrix_sha256": digest(matrix.tolist())})
    return {"configuration": cfg, "prime": prime, "prefixes": records,
            "status": "PASS" if all(r["rank"] == r["expected_rank"] for r in records)
                      else "RANK_DROP",
            "scope": "Finite actual base only, with specified nonzero minors; no extrapolation."}

def main():
    out = Path(__file__).with_name("anchor4_results")
    out.mkdir(exist_ok=True)
    summary = []
    for n, h in CASES:
        cfg = configuration(n, h)
        for prime in PRIMES:
            result = verify(cfg, prime)
            path = out/f"anchor4_n{n}_h{h}_mod{prime}.json"
            path.write_text(json.dumps(result, indent=2)+"\n")
            brief = {"n": n, "h": h, "prime": prime, "status": result["status"],
                     "known_negative": cfg["is_known_negative_control"],
                     "ranks": [r["rank"] for r in result["prefixes"]],
                     "expected": [r["expected_rank"] for r in result["prefixes"]],
                     "file": path.name}
            summary.append(brief)
            print(json.dumps(brief), flush=True)
    (out/"VERIFICATION.json").write_text(json.dumps(summary, indent=2)+"\n")

if __name__ == "__main__":
    main()
