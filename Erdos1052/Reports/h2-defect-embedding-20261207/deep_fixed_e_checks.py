"""Exact regressions for the bounded-prefix-defect proof.
No H2 exponent search or finite-class exclusion is performed.
Synthetic states test identities/inequalities; known E controls are outside H2.
"""
from pathlib import Path
from functools import lru_cache
import hashlib, json, math

def v(n, p):
    out = 0
    while n % p == 0:
        out += 1
        n //= p
    return out

def prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))

@lru_cache(None)
def factors(n):
    ans = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            ans[d] = ans.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        ans[n] = ans.get(n, 0) + 1
    return ans

def children(n):
    f = factors(n + 1)
    assert all(exponent == 1 for p, exponent in f.items() if p not in (2, 5))
    return frozenset(p for p in f if p not in (2, 5))

def closure(n):
    pending = [p for p in factors(n) if p not in (2, 5)]
    out = set()
    while pending:
        p = pending.pop()
        if p in out:
            continue
        assert prime(p)
        out.add(p)
        pending.extend(children(p))
    return frozenset(out)

leaf_checks = 0
for h in range(2, 17):
    leaf = 2**h - 1
    for k in range(1, 33):
        d0 = 2**k // leaf + 1
        if d0 % 2 == 0:
            d0 += 1
        for delta in (d0, d0+2, d0+4):
            dn = leaf*delta - 2**k
            assert dn > 0 and dn % 2 == 1
            assert dn >= 2**(h-1)-1
            assert 4*delta*dn > 2**k
            leaf_checks += 1

states = comparisons = locks = 0
for D in range(1, 10):
    odd = range(1, D+1, 2)
    for C in (1, 5, 25):
        for k in range(1, 25):
            for h in range(1, k+3):
                for delta in odd:
                    for dn in odd:
                        CB = 2**h * delta - dn
                        if CB <= 0 or CB % C:
                            continue
                        numerator = 2**k + delta
                        if numerator % CB:
                            continue
                        q = numerator // CB
                        if q < 3 or q % 2 == 0:
                            continue
                        B = CB // C
                        states += 1
                        assert C*B*q == 2**k + delta
                        if 2**k <= 2*D:
                            continue
                        assert h < k
                        s = k-h
                        z = delta*q - 2**s
                        assert z >= 1
                        assert 2**h*z == dn*q + delta
                        assert z*CB == delta*delta + dn*2**s
                        assert CB <= D*D*(q+1) <= 2*D*D*q
                        comparisons += 1
                        if q > 4*D**3:
                            qp = 2**h*q-1
                            assert C*qp > 2*D*D*B
                            locks += 1

graph_edges = graphs = cycles = modular_returns = 0
for A in range(1, 64, 2):
    for D in range(1, 16):
        adj = {d: [] for d in range(1, D+1, 2)}
        incoming = {}
        for d in adj:
            for h in range(1, (A+D).bit_length()+1):
                dn = 2**h*d-A
                if dn not in adj:
                    continue
                assert dn not in incoming
                incoming[dn] = (d, h)
                assert h == v(A+dn, 2)
                assert d == (A+dn)//2**h
                adj[d].append((dn, h))
                graph_edges += 1
        # Enumerate simple directed cycles. Indegree <= 1 makes their edge
        # labels unique; a cyclic tuple is canonicalized at its smallest state.
        found = set()
        def walk(start, cur, visited, heights):
            for nxt, h in adj[cur]:
                if nxt == start:
                    found.add((tuple(visited), tuple(heights+[h])))
                elif nxt not in visited and nxt >= start:
                    walk(start, nxt, visited+[nxt], heights+[h])
        for start in adj:
            walk(start, start, [start], [])
        for vertices, heights in found:
            assert vertices[0] == min(vertices)
            M, intercept = 1, 0
            for h in heights:
                M *= 2**h
                intercept = 2**h*intercept+1
            for p in (3, 7, 11, 13):
                x = 0
                for period in range(1, p+1):
                    x = (M*x-intercept) % p
                    if x == 0:
                        break
                else:
                    raise AssertionError("affine permutation did not return")
                modular_returns += 1
            cycles += 1
        graphs += 1

controls = []
for a, e, P in [
    (2, 1, {3}),
    (6, 1, {3, 7, 13}),
    (18, 4, {3, 7, 11, 13, 19, 37, 79, 109, 157, 313}),
]:
    assert all(prime(p) and p not in (2, 5) for p in P)
    assert (2**a+1)*(5**e+1)*math.prod(p+1 for p in P) == 2**(a+1)*5**e*math.prod(P)
    D2, D5 = closure(2**a+1), closure(5**e+1)
    assert D2.isdisjoint(D5) and D2 | D5 == P
    Y = sum(v(p+1, 2) for p in D5)
    X = e-sum(v(p+1, 5) for p in D5)
    seq = sorted(D2)
    def state(S):
        H = sum(v(p+1, 2) for p in S)
        W = sum(v(p+1, 5) for p in S)
        used = set().union(*(children(p) for p in S)) if S else set()
        roots = set(S)-used
        R = math.prod(roots)
        k, K = Y+H, X-W
        delta = 5**K*R-2**k
        assert K >= 0 and delta >= 1 and delta % 2 == 1
        return k, K, R, delta, roots
    empty = frozenset()
    best = {empty: state(empty)[3]}
    path = {empty: []}
    row_checks = 0
    for size in range(len(seq)+1):
        for S in [s for s in best if len(s) == size]:
            k, K, R, delta, roots = state(S)
            for p in seq:
                if p in S or not children(p) <= S:
                    continue
                assert children(p) <= roots
                T = S | {p}
                kn, Kn, Rn, dn, rn = state(T)
                h, w = v(p+1, 2), v(p+1, 5)
                Q = math.prod(children(p))
                assert dn == 2**h*delta-5**(K-w)*(R//Q)
                if not children(p) and w == 0:
                    assert dn >= (p-1)//2 and 4*delta*dn > 2**k
                candidate = max(best[S], dn)
                if T not in best or candidate < best[T]:
                    best[T] = candidate
                    path[T] = path[S]+[p]
                row_checks += 1
    final = frozenset(D2)
    assert state(final)[3] == 1
    controls.append({
        "a": a, "e": e, "X": X, "Y": Y,
        "binary_vertices": len(D2), "closed_prefixes": len(best),
        "row_identity_checks": row_checks,
        "minimum_peak_over_all_bottom_up_orders": best[final],
        "one_optimal_order": path[final],
        "inside_H2": False,
    })

result = {
    "passed": True,
    "scope": "Proof regressions and three known E controls; no H2 exclusion search",
    "pure_leaf_checks": leaf_checks,
    "synthetic_exact_states": states,
    "cofactor_comparisons": comparisons,
    "locking_checks": locks,
    "finite_predecessor_graphs": graphs,
    "predecessor_edges": graph_edges,
    "simple_cycles": cycles,
    "affine_modular_returns": modular_returns,
    "known_E_controls": controls,
    "formal_verification": False,
    "H2_proved": False,
    "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
print(json.dumps(result, indent=2))

