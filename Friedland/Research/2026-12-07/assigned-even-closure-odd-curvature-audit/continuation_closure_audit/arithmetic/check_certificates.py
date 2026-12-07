#!/usr/bin/env python3
"""Validate every finite-closure certificate using independent arithmetic.

The pinned producer is instrumented only at its successful GUC return.
All its original assertions remain enabled. The callback recomputes the
literal geometric hypotheses and local cuts without using its M/J arrays.
Every accepted disjoint case is additionally packed in full and checked.
No tangent-rank or generic-geometry conclusion is built into this script.
"""
import ast
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "continuation_closure_sources"
OUT = Path(__file__).resolve().parent
sys.path.insert(0, str(SRC))
import disjoint


class AuditError(RuntimeError):
    pass


def require(condition, data):
    if not condition:
        raise AuditError(repr(data))


def ceildiv(n, d):
    q, r = divmod(n, d)
    return q + bool(r)


def expected(s, m):
    a = 2*s
    return ceildiv(a*m*m, a+2*m-2)


def tail_threshold(s):
    d = s-1
    return 2*d*d+d-3-(-1)**d


hist = Counter()
digest = hashlib.sha256()
guc_shapes = Counter()
shared_slot_count = 0
shared_positive_entries = 0
pure_core_sizes = Counter()


def record(kind, certificate):
    hist[kind] += 1
    digest.update(json.dumps([kind, certificate], separators=(",", ":")).encode())
    digest.update(b"\n")


def verify_guc(v):
    s, m, h = (v[n] for n in ("s", "m", "h"))
    r = expected(s, m)
    d = s-1
    W = m-h
    k = r-s*W
    e = d-h
    Q = h*h-k
    L = min(h, k, (d-2*e)//2)
    F = v["F"]
    z = v["z"]
    require(s >= 5 and m >= 2*s and 1 <= h <= d, (s, m, h))
    require(1 <= k <= h*h and L >= 1, ("core", s, m, h, k, L))
    require(F == 0 or F >= 2, ("filler", F))
    U = Q-e*F
    require(U > 0, ("U", U))
    require(len(z) == s and all(isinstance(b, int) and b >= 0 for b in z)
            and sum(z) <= k, ("owners", z, k))
    require(2*e+2*L <= d, ("strip slot cap", e, L, d))
    residuals = []
    certificates = []
    head_total = F
    for j in (0, 1):
        p = v["p"+str(j)]
        q2, q3, x, y = p
        require(isinstance(q2, int) and isinstance(q3, int) and q2 >= 0 and q3 >= 0,
                ("head counts", p))
        w = 2*q2+3*q3
        require(w >= 2 and w == v["w"+str(j)], ("width", w, v["w"+str(j)]))
        head_total += w
        require(len(x) == len(y) == s, ("quota lengths", s))
        for q, ns in ((q2, x), (q3, y)):
            require(all(isinstance(c, int) and 0 <= c <= q*L for c in ns),
                    ("per-pair cap", q, L, ns))
            require(sum(ns) <= q*k, ("total slot budget", q, k, sum(ns)))
        A = U-2*e*w
        residuals.append([max(0, A-4*x[i]-6*y[i]) for i in range(s)])
        certificates.append([q2, q3, list(x), list(y)])
    require(head_total == W, ("head/core dimension", head_total, W))
    for i, zi in enumerate(z):
        if zi == 0:
            M = 0
        elif zi == 1:
            M = min(U, 2*h-2)
        else:
            M = min(2*U, 2*zi*(h-1))
        J = min(U, zi*(2*h-zi-1)) if zi <= h else U
        u, vv = residuals[0][i], residuals[1][i]
        require(max(0, u+vv-M, u-J, vv-J) == 0,
                ("literal local corank", s, m, h, i, zi, U, u, vv, M, J))
    S = r*(m+d)-s*m*m
    widths = [2*p[0]+3*p[1] for p in certificates]
    A0, A1 = (U-2*e*w for w in widths)
    require(s*(A0+A1) == 2*k*(m-1)-2*S,
            ("independent budget identity", s, m, h))
    guc_shapes[("filler", F)] += 1
    guc_shapes[("zero_width_three", any(p[1] == 0 for p in certificates))] += 1
    guc_shapes[("zero_width_two", any(p[0] == 0 for p in certificates))] += 1
    record("guc", [s, m, h, F, z, certificates])


original_plan = disjoint.plan


def checked_disjoint_plan(s, k, full=False):
    global shared_slot_count, shared_positive_entries
    # Producer assertions still reject ineligible candidates. The full
    # packing adds checks not run by scan.py's original full=False call.
    result = original_plan(s, k, full=True)
    m, W, S, R, blocks = result
    d = s-1
    H = d-1
    A = d*d-k
    n = s-k
    require((s+1)//2 <= k <= d and n > 0 and n % 2 == 0, ("shared domain", s, k))
    require(m == ceildiv(s*d*d, k)-d and W == m-d, ("first width", s, k, m))
    require(expected(s, m) == s*W+k, ("shared point count", s, k, m))
    require(S == k*(m+d)-s*d*d and 0 <= S < n, ("shared slack", s, k, S))
    require(A >= 2*H and A % 2 == 1, ("matrix tangent dimensions", A, H))
    require(s*A == k*(W+H)-S, ("shared total identity", s, k))
    # Reconstruct the partition without calling the source's components().
    comps = []
    p = 0
    for length in [2]*n+[1]*(k-n):
        comps.append(tuple(range(p, p+length)))
        p += length
    require(p == s and len(comps) == k, ("partition", s, k, comps))
    require(len(blocks) == 4, ("number of block families", len(blocks)))
    total_width = 0
    scalar_slots = [[0, 0] for _ in range(s)]
    grouped_quotas = {}
    for j, B, slots in blocks:
        require(j in (0, 1) and B in (2, 3) and len(slots) > 0,
                ("block family", j, B, len(slots)))
        require((j, B) not in grouped_quotas, ("duplicate block family", j, B))
        total_width += B*len(slots)
        counts = [0]*s
        for slot in slots:
            require(all(isinstance(i, int) and 0 <= i < s and
                        isinstance(v, int) and 1 <= v <= d//2
                        for i, v in slot.items()), ("local block cap", slot, d))
            require(sum(slot.values()) <= k, ("block total capacity", slot, k))
            for component in comps:
                require(sum(i in slot for i in component) <= 1,
                        ("disjoint positive support", component, slot))
            for i, v in slot.items():
                counts[i] += v
                scalar_slots[i][j] += 2*B*v
            shared_slot_count += 1
            shared_positive_entries += len(slot)
        grouped_quotas[j, B] = counts
        require(sum(counts) == len(slots)*k, ("all mark tokens used", j, B))
        for component in comps:
            T = sum(counts[i] for i in component)
            require(ceildiv(T, len(slots)) <= d//2, ("component slot cap", T, len(slots)))
            if len(component) == 2:
                require(T < 2*len(slots), ("double strict packing bound", T, len(slots)))
    require(total_width == W, ("shared head dimensions", total_width, W))
    for i in range(s):
        for j in (0, 1):
            actual = max(0, A-scalar_slots[i][j])
            require(actual == R[i][j] and 1 <= actual <= 2*H,
                    ("actual shared residual", s, k, i, j, actual, R[i][j]))
    for component in comps:
        require(sum(R[i][j] for i in component for j in (0, 1)) <= 2*H,
                ("component core tangent budget", component))
    # Independent exact lower-envelope test, including the singleton after
    # each double, rather than relying on a picture of the crossings.
    intercept = [0]
    for ell, component in enumerate(comps):
        if ell:
            intercept.append(intercept[-1]+2*ell-1)
        if len(component) == 2:
            intercept.append(intercept[-1]+2*ell)
    require(len(intercept) == s, ("intercept length", len(intercept), s))
    for ell, component in enumerate(comps):
        values = [b-2*i*ell for i, b in enumerate(intercept)]
        require(tuple(i for i, b in enumerate(values) if b == min(values)) == component,
                ("actual owner ties", s, k, ell))
    record("shared", [s, m, k, R, [[j, B, grouped_quotas[j, B]]
                                 for j in (0, 1) for B in (2, 3)]])
    return result


disjoint.plan = checked_disjoint_plan


class Instrument(ast.NodeTransformer):
    def visit_FunctionDef(self, node):
        if node.name != "independent":
            return node
        class Returns(ast.NodeTransformer):
            def visit_Return(self, ret):
                if isinstance(ret.value, ast.Constant) and ret.value.value is True:
                    check = ast.Expr(ast.Call(ast.Name("verify_guc", ast.Load()),
                                              [ast.Call(ast.Name("locals", ast.Load()), [], [])], []))
                    return [ast.copy_location(check, ret), ret]
                return ret
        return Returns().visit(node)


tree = Instrument().visit(ast.parse((SRC/"scan.py").read_text()))
ast.fix_missing_locations(tree)
producer = {"__name__": "pinned_scan_for_independent_audit", "verify_guc": verify_guc}
exec(compile(tree, str(SRC/"scan.py"), "exec"), producer)


def verify_pure(s, m):
    r = expected(s, m)
    require(r % s == 0, ("pure count divisibility", s, m, r))
    h = m-r//s
    W = m-h
    e = s-1-h
    require(0 <= h <= s-1 and r == s*W and h*h <= e*W,
            ("pure core capacity", s, m, r, h, W, e))
    pure_core_sizes[h] += 1
    record("pure", [s, m, h, r])


def main():
    start = time.monotonic()
    counts = Counter()
    small_counts = Counter()
    all_widths = small_widths = skipped = small_skipped = 0
    uncovered = []
    for s in range(5, 100):
        local = Counter()
        require(tail_threshold(s) == producer["tail"](s), ("tail", s))
        known = set()
        for m in range(2*s, tail_threshold(s)):
            all_widths += 1
            small_widths += int(s <= 42)
            r = expected(s, m)
            d = s-1
            require(r == s*(m-d)+ceildiv(s*d*d, m+d), ("rank identity", s, m))
            require(r == producer["rank"](s, m), ("producer rank", s, m))
            if m >= 2*s+2:
                old = expected(s, m-2)
                require(r <= old+2*s, ("monotone correction", s, m))
                if r == old+2*s:
                    require(m-2 in known, ("parity induction predecessor", s, m))
                    require(old >= s*((m-2)-d), ("universal border budget", s, m))
                    known.add(m)
                    skipped += 1
                    small_skipped += int(s <= 42)
                    continue
            before = hist.copy()
            method = producer["solve"](s, m)
            if method == "pure":
                verify_pure(s, m)
            elif method == "independent":
                require(hist["guc"] == before["guc"]+1, ("missing GUC callback", s, m))
            elif method == "shared":
                require(hist["shared"] == before["shared"]+1, ("missing shared callback", s, m))
            elif method == "uncovered":
                uncovered.append([2*s, m, r])
            else:
                raise AuditError(("unexpected method needs its own checker", s, m, method))
            local[method] += 1
            counts[method] += 1
            if s <= 42:
                small_counts[method] += 1
            # The literal witnesses are independently replayed by the root
            # audit. Here this records only the exact seed reduction, not rank.
            known.add(m)
        print("s", s, dict(local), flush=True)
    expected_missing = json.loads((SRC/"uncovered.json").read_text())
    require(uncovered == expected_missing, ("literal remainder differs", uncovered))
    require(sum(counts.values())+skipped == all_widths, ("width accounting",))
    require(sum(small_counts.values())+small_skipped == small_widths, ("small width accounting",))
    result = {
        "source_commit": "ed3741841196fa3acf1520eb2624d465b0ca8a50",
        "all": {"s": [5, 99], "widths": all_widths, "anchors": sum(counts.values()),
                "propagated_widths": skipped, "methods": dict(counts)},
        "reduced": {"s": [5, 42], "widths": small_widths, "anchors": sum(small_counts.values()),
                    "propagated_widths": small_skipped, "methods": dict(small_counts)},
        "validated_certificates": dict(hist),
        "certificate_stream_sha256": digest.hexdigest(),
        "shared_head_blocks_explicitly_packed": shared_slot_count,
        "shared_positive_pair_block_entries": shared_positive_entries,
        "pure_core_size_range": [min(pure_core_sizes), max(pure_core_sizes)],
        "guc_shapes": {str(key): value for key, value in guc_shapes.items()},
        "uncovered": uncovered,
        "seconds": round(time.monotonic()-start, 3),
        "status": "PASS: exact arithmetic certificates and finite induction; geometry and literal ranks reviewed separately",
    }
    (OUT/"certificate_audit.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
