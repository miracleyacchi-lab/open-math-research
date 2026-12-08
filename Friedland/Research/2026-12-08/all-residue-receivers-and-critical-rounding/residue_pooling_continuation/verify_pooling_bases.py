"""Fixed actual finite bases for a proposed uniform C2-packet pooling proof.

No parameter scan, seed retry, or inference beyond the separately proved
growth reductions. All factors and actual nonzero modular minors are saved.
"""
from pathlib import Path
from random import Random
import hashlib
import json
import numpy as np

CASES = (("residue1_three_packets", 8, 1, 1),
         ("residue2_three_packets", 9, 2, 2))
PRIMES = (1009, 1013)

def unit(d, i):
    return [int(j == i) for j in range(d)]

def tensor(x, y, z):
    return [a*b*c for a in x for b in y for c in z]

def rref(matrix, prime):
    a = np.array(matrix, dtype=np.int64, copy=True) % prime
    row = 0
    pivots = []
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
    assert a.shape[0] == a.shape[1]
    result = 1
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
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

def configuration(name, b, extra, probes):
    seed_text = f"residue-pooling-base-v1:20261208:{name}"
    seed = int.from_bytes(hashlib.sha256(seed_text.encode()).digest()[:8], "big")
    rng = Random(seed)
    def vector(d):
        return [rng.randint(1, 7) for _ in range(d)]
    own = []
    for packet in range(3):
        z0, z1 = unit(6, 2*packet), unit(6, 2*packet+1)
        for z in (z0, z1, [a+b for a, b in zip(z0, z1)]):
            own.append({"A": vector(3), "B": vector(b), "C": z})
    return {"name": name, "dimensions": [3,b,6], "seed_text": seed_text,
            "seed_integer": str(seed), "resampling_attempts": 0,
            "own": own,
            "C_only_pairs": [{"A": vector(3), "B": vector(b)} for _ in range(extra)],
            "A_only_probes": [{"B": vector(b), "C": vector(6)} for _ in range(probes)]}

def vectors(cfg):
    _, b, c = cfg["dimensions"]
    own, extra, probes = [], [], []
    for p in cfg["own"]:
        x, y, z = p["A"], p["B"], p["C"]
        own += [tensor(unit(3, i), y, z) for i in range(3)]
        own += [tensor(x, unit(b, i), z) for i in range(b)]
        own += [tensor(x, y, unit(c, i)) for i in range(c)]
    for p in cfg["C_only_pairs"]:
        extra += [tensor(p["A"], p["B"], unit(c, i)) for i in range(c)]
    for p in cfg["A_only_probes"]:
        probes.append([tensor(unit(3, i), p["B"], p["C"]) for i in range(3)])
    return own, extra, probes

def main():
    out = Path(__file__).with_name("results")
    out.mkdir(exist_ok=True)
    summaries = []
    for name, b, extra_count, max_e in CASES:
        cfg = configuration(name, b, extra_count, max_e)
        own, extra, probe_blocks = vectors(cfg)
        ambient = 18*b
        for prime in PRIMES:
            own_rank = len(rref(own, prime)[1])
            all_rows = own + extra
            prefixes = []
            for e in range(max_e+1):
                if e:
                    all_rows += probe_blocks[e-1]
                _, pivots = rref(np.array(all_rows, dtype=np.int64).T, prime)
                expected = min(ambient, 9*(b+7)+6*extra_count+3*e)
                record = {"E": e, "rank": len(pivots), "expected_rank": expected,
                          "generator_indices": pivots, "integer_vectors_sha256": digest(all_rows)}
                if len(pivots) == ambient:
                    minor = [all_rows[i] for i in pivots]
                    det = determinant_mod(minor, prime)
                    assert det != 0
                    record["full_minor_determinant_mod_prime"] = det
                prefixes.append(record)
            result = {"configuration": cfg, "prime": prime, "own_rank": own_rank,
                      "expected_own_rank": min(ambient,9*(b+7)), "prefixes": prefixes,
                      "status": "PASS" if all(p["rank"] == p["expected_rank"] for p in prefixes) else "RANK_DROP",
                      "scope": "Exact actual finite base only. Uniform consequences require the separate symbolic assembly and growth proof."}
            path = out/f"{name}_mod_{prime}.json"
            path.write_text(json.dumps(result,indent=2)+"\n")
            summary = {"case":name,"prime":prime,"status":result["status"],"own_rank":own_rank,
                       "ranks":[p["rank"] for p in prefixes],"expected":[p["expected_rank"] for p in prefixes],
                       "final_minor_mod_prime":prefixes[-1].get("full_minor_determinant_mod_prime"),"result_file":path.name}
            summaries.append(summary)
            print(json.dumps(summary),flush=True)
    summary = {"status":"PASS" if all(r["status"]=="PASS" for r in summaries) else "OBSERVED_RANK_DROPS",
               "cases":summaries,"resampling_attempts":0}
    (out/"VERIFICATION.json").write_text(json.dumps(summary,indent=2)+"\n")
    return 0 if summary["status"]=="PASS" else 1

if __name__ == "__main__":
    raise SystemExit(main())
