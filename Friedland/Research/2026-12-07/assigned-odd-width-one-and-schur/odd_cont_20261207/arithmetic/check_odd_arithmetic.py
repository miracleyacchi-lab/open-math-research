#!/usr/bin/env python3
"""Exact bounded audit of the odd-core parameter reductions.

This checks arithmetic only. It does not assert any unproved geometric
rank for the extended h=t+1/t+2 construction.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import time

OUT = Path(__file__).resolve().parent


def up(n, d):
    q, rem = divmod(n, d)
    return q + (rem != 0)


def rcrit(a, m):
    return up(a*m*m, a+2*m-2)


def extended(a, m):
    t = (a-3)//2
    c = a-2
    D = 2*m+c
    C = a*c*c
    h = t+1 if (m-t-1) % 2 == 0 else t+2
    nu = 2*h-c
    q = (m-h)//2
    r = rcrit(a, m)
    k = r-a*q
    gamma = 4*k-a*nu
    U = h*h-k
    Z = a*U-2*k*(h-1)
    sigma = r*D-a*m*m
    return dict(a=a, m=m, t=t, c=c, C=C, D=D, h=h, nu=nu,
                q=q, r=r, k=k, gamma=gamma, U=U, Z=Z, sigma=sigma)


def tail(a, parity):
    c = a-2
    C = a*c*c
    return (C-c)//2 if parity else 2*up(C-3*c, 12)


def old_same_parity_last(t):
    if t == 1:
        return 19
    if t == 2:
        return 26
    return 2*t*t+5*t+6


def old_other_parity_last(t):
    limit = ((t+1)*(4*t*t-1)-1)//(6*t+5)
    parity = (t+1) % 2
    return limit-(limit-parity) % 2


def main():
    begin = time.monotonic()
    counts = Counter()
    digest = hashlib.sha256()
    edge = []
    for a in range(5, 32, 2):
        t = (a-3)//2
        c = a-2
        C = a*c*c
        M1 = tail(a, 1)
        M0 = tail(a, 0)
        assert M0 >= a and M1 >= a and M0 % 2 == 0 and M1 % 2 == 1
        for parity, M in ((0, M0), (1, M1)):
            v = extended(a, M)
            kap = up(a*v["nu"], 4)
            g0 = 4*kap-a*v["nu"]
            assert v["k"] == kap and g0 == (3 if parity == 0 else 1)
            assert v["sigma"] == (2 if parity == 0 and a % 3 == 1 else 0)
            prev = extended(a, M-2)
            assert prev["k"] > up(a*prev["nu"], 4)
            assert v["Z"] == (C-g0*(2*c+v["nu"]))//4
            assert v["q"] == up(v["Z"], g0)
        # Exhaust every width through the odd parity plateau boundary,
        # plus both immediate successors; all earlier regimes are included.
        for m in range(a, M1+3):
            r = rcrit(a, m)
            D = 2*m+c
            sigma = r*D-a*m*m
            q0, k0 = divmod(r, a)
            h0 = m-2*q0
            assert q0 >= 1 and h0 >= 1 and h0 % 2 == m % 2
            assert 0 <= sigma < D
            old = []
            for h in range(1, t+1):
                if (m-h) % 2:
                    continue
                q = (m-h)//2
                if q < 1:
                    continue
                k = r-a*q
                B = h*h-(2*(t-h)+1)*q
                assert 2*B == D*h-c*m
                assert k == up(a*B, D)
                assert a*(B-k) == 2*k*(m-1)-sigma
                if k >= 0:
                    old.append((h, q, k, B))
                    assert h >= h0 and (h-h0) % 2 == 0
                    j = (h-h0)//2
                    assert k == k0+a*j
                    B0 = h0*h0-(2*(t-h0)+1)*q0
                    assert B-k == B0-k0+2*j*(m-1)
                    # Exact zero-partial-corank classification.
                    assert (B-k <= 0) == (k == 0 or (k == 1 and B == 1))
                    counts["old_admissible_core_choices"] += 1
            assert [x[0] for x in old] == list(range(h0, t+1, 2))
            expected_old = (m <= old_same_parity_last(t) if m % 2 == t % 2
                            else m*(6*t+5) < (t+1)*(4*t*t-1))
            assert bool(old) == expected_old
            v = extended(a, m)
            h, nu, q, k = (v[x] for x in ("h", "nu", "q", "k"))
            U, Z, gamma = (v[x] for x in ("U", "Z", "gamma"))
            assert h in (t+1, t+2) and nu in (1, 3) and q >= 1
            assert m == h+2*q
            assert k == up(a*nu*D+C, 4*D)
            assert 1 <= k <= h*h-1
            assert gamma >= 1
            Bext = h*h+nu*q
            assert 4*Bext == nu*D+c*c
            assert a*(Bext-k) == 2*k*(m-1)-sigma
            assert Bext-k > 0 and gamma*q-Z == sigma
            assert 4*sigma == gamma*D-C
            assert bool(old) == (k >= a)
            if not old:
                assert h0 == h and k0 == k and k < a
                assert U >= 2*h-2 and Z >= 0
                counts["missing_old_core_regime"] += 1
            kap = up(a*nu, 4)
            g0 = 4*kap-a*nu
            assert g0 == (3 if m % 2 == 0 else 1)
            assert (k == kap) == (g0*D >= C)
            assert (k == kap) == (m >= tail(a, m % 2))
            assert (k <= a) == ((4-nu)*D >= c*c)
            if nu == 1:
                assert (k <= h) == (D >= a*c)
            else:
                assert k > h
            if m >= 18:
                # The analytic split obstruction uses this lower bound.
                ell_lower = (2*m)//5+1
                assert ell_lower*(ell_lower-1) > 3*m-3 >= sigma
            assert 2*m**3+12*m*m-95*m+50 > 0
            counts["widths"] += 1
            counts["nu_"+str(nu)] += 1
            counts["eventual_tail"] += int(k == kap)
            digest.update(json.dumps([a, m, h0, k0, h, k, U, gamma, Z, sigma],
                                     separators=(",", ":")).encode()+b"\n")
        if a in (5, 7, 9):
            candidates = {a, a+1, M0-2, M0, M1-2, M1,
                          old_same_parity_last(t), old_same_parity_last(t)+2,
                          old_other_parity_last(t), old_other_parity_last(t)+2}
            for m in sorted(x for x in candidates if x >= a):
                v = extended(a, m)
                v["old_core_exists"] = v["k"] >= a
                v["h0"] = m-2*(v["r"]//a)
                v["k0"] = v["r"] % a
                edge.append(v)
        # Safe spanning-only even tail: q>=Z, rather than assuming
        # the three Schur rows from one block are mutually generic.
        v0 = extended(a, M0)
        nu0, h, kap = v0["nu"], v0["h"], v0["k"]
        safe = (C-5*c-2*nu0)//2
        assert safe % 2 == 0 and safe >= M0
        assert safe == h+2*v0["Z"]
        sv = extended(a, safe)
        assert sv["k"] == kap and sv["q"] == sv["Z"]
        print(a, {"tail_even": M0, "tail_odd": M1, "safe_even_spanning_tail": safe,
                  "old_same_last": old_same_parity_last(t),
                  "old_other_last": old_other_parity_last(t)}, flush=True)
    result = dict(
        scope="All odd a=5,7,...,31; every integer a<=m<=M_odd(a)+2; all old cores h<=t",
        counts=dict(counts), arithmetic_stream_sha256=digest.hexdigest(),
        edge_cases=edge, seconds=round(time.monotonic()-begin, 3),
        status="PASS: arithmetic only; no extended-core geometric rank or odd closure is inferred",
    )
    (OUT/"odd_arithmetic_results.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k != "edge_cases"}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
