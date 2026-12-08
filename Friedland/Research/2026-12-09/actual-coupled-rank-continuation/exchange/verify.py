"""Exact actual-factor checks; no retries or saved matrix payloads."""
from pathlib import Path
from random import Random
import hashlib
import importlib.util
import json
import numpy as np

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[2]
LOCAL = RESEARCH / "2026-12-08/shared-factor-first-order-completion/local/verify.py"
LITERAL = RESEARCH / "2026-12-08/full-proof-audit-and-two-arm-reconciliation/independent_check.py"
assert hashlib.sha256(LOCAL.read_bytes()).hexdigest() == "32a541093b3ad612024fcdb7507f567b983e6073629faa820ae588ed764d5d7c"
assert hashlib.sha256(LITERAL.read_bytes()).hexdigest() == "6a5f0c90e52c05a16c0af100698ca3b76b7ce06dd91958bea504de969820f3c5"

def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

local = module(LOCAL, "local_controls")
literal = module(LITERAL, "literal_controls")
PRIMES = (1009, 1013)

def nullspace(mat, prime):
    a = np.asarray(mat, dtype=np.int64).copy() % prime
    piv = []
    for col in range(a.shape[1]):
        row = len(piv)
        hits = np.flatnonzero(a[row:, col])
        if not len(hits):
            continue
        j = row + int(hits[0])
        a[[row, j]] = a[[j, row]]
        a[row] = a[row] * pow(int(a[row, col]), -1, prime) % prime
        coeff = a[:, col].copy()
        coeff[row] = 0
        a = (a - coeff[:, None] * a[row]) % prime
        piv.append(col)
        if len(piv) == a.shape[0]:
            break
    free = [j for j in range(a.shape[1]) if j not in piv]
    ker = np.zeros((a.shape[1], len(free)), dtype=np.int64)
    for h, j in enumerate(free):
        ker[j, h] = 1
        ker[piv, h] = -a[:len(piv), j] % prime
    assert not np.any(np.asarray(mat) @ ker % prime)
    return ker

def unit(n, *indices):
    return [indices.count(i) for i in range(n)]

def digest(value):
    return hashlib.sha256(json.dumps(value, separators=(",", ":")).encode()).hexdigest()

def witness(a, b, t):
    assert t >= 3 and t % 2 and (a+b) % 2 and t < min(a, b)
    own = [([1, i+1], unit(a, i), unit(b, i)) for i in range(t)]
    probes = [(unit(a, t), unit(b, t))]
    for i in range(t, a):
        for j in range(t, b):
            if (i, j) != (t, t):
                probes.append((unit(a, i), unit(b, j)))
    for i in range(3, t, 2):
        probes.append((unit(a, i, i+1), unit(b, t)))
    row_left = []
    for h, j in enumerate(range(t+1, b)):
        left = h % 2
        row_left.append((left, j))
        rest = [i for i in range(t) if i != left]
        for i in range(0, len(rest), 2):
            probes.append((unit(a, *rest[i:i+2]), unit(b, j)))
    col_left = []
    u = a-t
    for h, i in enumerate(range(t, a)):
        left = 1 if u % 2 and h == u-1 else h % 2
        col_left.append((i, left))
        rest = [j for j in range(t) if j != left]
        for j in range(0, len(rest), 2):
            probes.append((unit(a, i), unit(b, *rest[j:j+2])))
    for h in range(0, len(row_left)-1, 2):
        i, j = row_left[h]
        k, ell = row_left[h+1]
        assert i != k
        probes.append((unit(a, i, k), unit(b, j, ell)))
    for h in range(0, len(col_left)-1, 2):
        i, j = col_left[h]
        k, ell = col_left[h+1]
        assert j != ell
        probes.append((unit(a, i, k), unit(b, j, ell)))
    if len(row_left) % 2:
        assert len(col_left) % 2
        i, j = row_left[-1]
        k, ell = col_left[-1]
        assert i != ell
        probes.append((unit(a, i, k), unit(b, j, ell)))
    probes.append((unit(a, 0, 1, 2), unit(b, t)))
    E = (2*a*b-t*(a+b)-1)//2
    assert len(probes) == E
    return own + [([1, 0], y, z) for y, z in probes]

def local_kernel(a, b, t, points, prime):
    columns = local.columns(a, b, points)
    indices, _, _ = local.initial_columns(a, b, t, len(points)-t)
    partial = columns[:, indices]
    ker = nullspace(partial.T, prime)
    assert ker.shape[1] == 1
    return ker[:, 0].reshape(2, a, b)

def gradients(F, y, z, prime):
    ga = np.stack([F[h] @ np.array(z) % prime for h in range(2)], axis=1)
    gb = np.stack([np.array(y) @ F[h] % prime for h in range(2)], axis=1)
    assert not np.any(np.array(y) @ ga % prime)
    assert not np.any(np.array(z) @ gb % prime)
    return ga, gb

def local_checks():
    records = []
    for a, b, t in [(4, 5, 3), (5, 6, 3), (6, 7, 3),
                    (6, 7, 5), (7, 8, 5), (8, 9, 7)]:
        direct = witness(a, b, t)
        transposed = [(x, z, y) for x, y, z in witness(b, a, t)]
        for transpose, points in [(False, direct), (True, transposed)]:
            for prime in PRIMES:
                F = local_kernel(a, b, t, points, prime)
                ga, gb = gradients(F, points[t][1], points[t][2], prime)
                ranks = [literal.rank(ga, prime), literal.rank(gb, prime)]
                assert ranks == ([0, 2] if transpose else [2, 0])
                records.append({"a": a, "b": b, "t": t, "E": len(points)-t,
                                "transpose": transpose, "prime": prime,
                                "conormal": 1, "gradient_ranks": ranks,
                                "integer_factors_sha256": digest(points)})
    return records

def global_tuple(a, b, p, t, k):
    rng = Random(261209 + 10000*a + 100*b + 13*p + k)
    vec = lambda n: [rng.randrange(1, 98) for _ in range(n)]
    points = []
    for i in range(p):
        for _ in range(t):
            x = [0] * (2*p)
            x[2*i:2*i+2] = vec(2)
            points.append((x, vec(a), vec(b)))
    points.extend((vec(2*p), vec(a), vec(b)) for _ in range(k))
    return points

def global_check(a, b, p, t, k, prime):
    r = p*t+k
    assert 2*a*b-t*(a+b-2)-2*r == 1
    points = global_tuple(a, b, p, t, k)
    forms = []
    for i in range(p):
        own = list(range(i*t, (i+1)*t))
        order = own + [j for j in range(r) if j not in own]
        loc = [(points[j][0][2*i:2*i+2] if j in own else [1, 0],
                points[j][1], points[j][2]) for j in order]
        forms.append(local_kernel(a, b, t, loc, prime))
    G, Phi = [], []
    individual = []
    for j in range(p*t, r):
        mats, cols = [], []
        for i, F in enumerate(forms):
            ga, gb = gradients(F, points[j][1], points[j][2], prime)
            ranks = (literal.rank(ga, prime), literal.rank(gb, prime))
            assert ranks == (2, 2)
            individual.append(list(ranks))
            mat = np.vstack([ga, gb])
            mats.append(mat)
            cols.append(mat @ np.array(points[j][0][2*i:2*i+2]) % prime)
        G.append(mats)
        Phi.append(np.stack(cols, axis=1))
    Phi = np.concatenate(Phi, axis=0)
    receiver_ranks = [literal.rank(np.concatenate(mats, axis=1), prime) for mats in G]
    # Pointwise Rado formula, with no symmetry hypothesis about this tuple.
    candidates = []
    for mask in range(1 << p):
        chosen = [i for i in range(p) if mask >> i & 1]
        dims = [literal.rank(np.concatenate([mats[i] for i in chosen], axis=1), prime)
                if chosen else 0 for mats in G]
        candidates.append(p-len(chosen)+sum(dims))
    pointwise_max = min(candidates)
    phi_rank = literal.rank(Phi, prime)
    assert phi_rank == pointwise_max == min(p, sum(receiver_ranks))
    assert len(set(receiver_ranks)) == 1
    full = literal.rank(literal.tangent_columns(2*p, a, b, points), prime)
    assert full == 2*p*a*b-p+phi_rank
    assert phi_rank >= min(p, 2*k)
    critical = (2*p*a*b+(2*p+a+b-2)-1)//(2*p+a+b-2)
    return {"a": a, "b": b, "p": p, "t": t, "k": k, "r": r,
            "prime": prime, "receiver_ranks": receiver_ranks,
            "pointwise_Rado_max": pointwise_max, "actual_mixed_rank": phi_rank,
            "full_original_rank": full, "ambient": 2*p*a*b,
            "r_is_critical_expected_rank": r == critical,
            "in_companion_uniform_branch": a <= b <= 2*p <= (a-1)*(b-1)
                and r == critical and t >= 5 and t < a,
            "all_individual_gradient_ranks_two": True,
            "integer_factors_sha256": digest(points)}

if __name__ == "__main__":
    locals_ = local_checks()
    globals_ = [global_check(*shape, prime)
                for shape in [(4, 7, 4, 3, 2), (4, 9, 6, 3, 1),
                              (4, 5, 2, 3, 3), (6, 7, 2, 5, 4),
                              (10, 11, 6, 7, 1), (6, 15, 8, 5, 2)]
                for prime in PRIMES]
    for records in (locals_, globals_):
        for i in range(0, len(records), 2):
            assert records[i]["integer_factors_sha256"] == records[i+1]["integer_factors_sha256"]
    result = {"status": "PASS", "primes": list(PRIMES),
              "rank_dependent_retries": 0, "same_integer_factors_across_primes": True,
              "constructed_partial_matrices": len(locals_),
              "literal_full_matrices": len(globals_),
              "local": locals_, "global": globals_,
              "full_conjecture_proved": False,
              "all_format_aggregate_rank_lower_bound_proved": False,
              "canonical_even_d1_t_ge_5_completion_proved_in_companion": True}
    (HERE / "VERIFICATION.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": "PASS", "constructed_partial_matrices": len(locals_),
                      "literal_full_matrices": len(globals_),
                      "global": globals_}))
