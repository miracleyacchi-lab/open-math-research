#!/usr/bin/env python3
"""Exact finite checks of source-order obstruction certificates.

Independent literature_audit implementation.  Standard library only.
Large source integers are NOT factored to verify a certificate: root activation
is checked by modular exponentiation and only the listed root closures are used.
Full source factorization is restricted to the finite regression range 1..36.
"""

from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import hashlib
import json


def v_p(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


@lru_cache(None)
def factor(n):
    assert n >= 1
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def prime(p):
    return p >= 2 and factor(p) == {p: 1}


@lru_cache(None)
def half_order(p):
    assert prime(p) and p != 2
    order = p - 1
    for q in factor(order):
        while order % q == 0 and pow(2, order // q, p) == 1:
            order //= q
    assert pow(2, order, p) == 1
    if order % 2:
        return None
    assert pow(2, order // 2, p) == p - 1
    return order // 2


@lru_cache(None)
def root_closure(p):
    assert prime(p) and p not in (2, 5)
    seen, pending = set(), {p}
    while pending:
        x = min(pending)
        pending.remove(x)
        if x in seen:
            continue
        seen.add(x)
        for q in factor(x + 1):
            if q not in (2, 5) and q not in seen:
                assert q < x
                pending.add(q)
    return frozenset(seen)


def closure(roots):
    vertices = set()
    for p in roots:
        vertices.update(root_closure(p))
    return vertices


def demands(roots, root_multiplicities=None):
    roots = tuple(roots)
    initial = root_multiplicities or {p: 1 for p in roots}
    amounts = dict(initial)
    vertices = closure(roots)
    for x in vertices:
        for q, e in factor(x + 1).items():
            if q not in (2, 5):
                amounts[q] = amounts.get(q, 0) + e
    return amounts


def source(d):
    fs = factor((1 << d) + 1)
    roots = {p: e for p, e in fs.items() if p not in (2, 5)}
    vertices = closure(roots)
    counts = demands(roots, roots)
    legal = all(e == 1 for e in counts.values())
    return {
        "d": d, "roots": roots, "vertices": vertices, "counts": counts,
        "legal": legal, "c": fs.get(5, 0),
        "X": fs.get(5, 0) + sum(v_p(x + 1, 5) for x in vertices),
    }


def collision_certificate(roots):
    roots = tuple(sorted(roots))
    assert 1 <= len(roots) <= 2
    indices = [half_order(p) for p in roots]
    assert None not in indices
    assert len({v_p(d, 2) for d in indices}) == 1
    index = lcm(*indices)
    counts = demands(roots)
    witnesses = [q for q, e in counts.items() if e >= 2]
    assert witnesses
    q = min(witnesses)
    suppliers = []
    if q in roots:
        suppliers.append({"kind": "source", "prime": q, "multiplicity": 1})
    for x in sorted(closure(roots)):
        if (x + 1) % q == 0:
            suppliers.append({"kind": "row", "parent": x,
                              "multiplicity": v_p(x + 1, q)})
    return {"kind": "closure_collision", "generator": index,
            "roots": list(roots), "root_half_orders": indices,
            "ordinary_witness": q, "suppliers": suppliers}


def square_certificate(q):
    n = half_order(q)
    assert n is not None and q not in (2, 5)
    index = n if pow(2, n, q * q) == q * q - 1 else n * q
    return {"kind": "source_square", "generator": index,
            "prime": q, "half_order": n}


def verify_certificate(cert, odd_multiple=1):
    assert odd_multiple >= 1 and odd_multiple % 2 == 1
    a = cert["generator"] * odd_multiple
    if cert["kind"] == "source_square":
        q = cert["prime"]
        assert prime(q) and q not in (2, 5)
        assert pow(2, a, q * q) == q * q - 1
    else:
        roots = cert["roots"]
        assert 1 <= len(roots) <= 2 and len(roots) == len(set(roots))
        for p in roots:
            assert prime(p) and p not in (2, 5)
            assert pow(2, a, p) == p - 1
        q = cert["ordinary_witness"]
        assert demands(roots)[q] >= 2
    return True


def extract_certificate(data):
    assert not data["legal"]
    roots = sorted(data["roots"])
    for p in roots:
        if data["roots"][p] >= 2:
            return square_certificate(p)
    for p in roots:
        if max(demands((p,)).values()) >= 2:
            return collision_certificate((p,))
    for p, q in combinations(roots, 2):
        if root_closure(p) & root_closure(q):
            return collision_certificate((p, q))
    raise AssertionError("Two-root completeness failed")


def old_boundary_formula(data, odd_tail):
    d = data["d"]
    k = v_p(d, 2)
    roots = set(data["roots"])
    if any(odd_tail % p == 0 for p in roots):
        return False
    for q in data["vertices"] - roots:
        n = half_order(q)
        if n is None or v_p(n, 2) != k:
            continue
        ratio = n // gcd(n, d)
        assert ratio > 1
        if odd_tail % ratio == 0:
            return False
    return True


def old_boundary_modular(data, odd_tail):
    a = data["d"] * odd_tail
    roots = set(data["roots"])
    for q in data["vertices"]:
        if q in roots:
            assert pow(2, a, q) == q - 1
            if pow(2, a, q * q) == q * q - 1:
                return False
        elif pow(2, a, q) == q - 1:
            return False
    return True


def packet_regressions(data):
    flags = weights = overloads = 0
    for row in data:
        a = row["d"]
        b = 1 << v_p(a, 2)
        u = a // b
        divs = [d for d in range(1, u + 1, 2) if u % d == 0]
        Q, packets = {}, {}
        for d in divs:
            value = (1 << (b * d)) + 1
            for e in divs:
                if e >= d:
                    break
                if d % e == 0:
                    assert value % Q[e] == 0
                    value //= Q[e]
            Q[d] = value
            factors = factor(value)
            roots = {p: v for p, v in factors.items() if p not in (2, 5)}
            vertices = closure(roots)
            packets[d] = {
                "legal": all(v == 1 for v in demands(roots, roots).values()),
                "vertices": vertices,
                "weight": factors.get(5, 0) + sum(v_p(p + 1, 5) for p in vertices),
            }
        pairwise = all(not (packets[d]["vertices"] & packets[e]["vertices"])
                       for d, e in combinations(divs, 2))
        flag = all(p["legal"] for p in packets.values()) and pairwise
        assert flag == row["legal"]
        flags += 1
        if not flag:
            continue
        assert sum(p["weight"] for p in packets.values()) == row["X"]
        weights += 1
        for B in range(row["X"]):
            picked, total = [], 0
            for d in divs:
                w = packets[d]["weight"]
                if not w:
                    continue
                picked.append(d)
                total += w
                if total > B:
                    break
            assert total > B and len(picked) <= B + 1
            generator = b * lcm(*picked)
            subsource = source(generator)
            assert subsource["legal"] and subsource["X"] >= total > B
            overloads += 1
    return {"capacity_flag_comparisons": flags,
            "exact_packet_weight_sums": weights,
            "small_overload_lcm_witnesses": overloads}


def large_path_control():
    for p in (199, 6520831, 13041661, 217361):
        assert prime(p)
    n = half_order(13041661)
    assert n == 2173610 == 2 * 5 * 217361
    assert 6520831 + 1 == (1 << 15) * 199
    assert 13041661 + 1 == 2 * 6520831
    assert root_closure(13041661) == frozenset((199, 6520831, 13041661))
    assert root_closure(41) == frozenset((3, 7, 41))
    ratio = Fraction(64, 41) * Fraction(13107200, 13041661)
    assert ratio == Fraction(838860800, 534708101)
    assert ratio - Fraction(25, 16) == Fraction(54070275, 8555329616)
    for X in (4, 5):
        Y = (5 ** X).bit_length() - 1
        assert Fraction(5 ** X, 1 << Y) < Fraction(64, 41) < ratio
    return {"verdict": "PASS", "half_order": n,
            "known_product": str(ratio),
            "scope": "Exact primes, rows, order and rational phase controls only; full source not factored."}


def main():
    data = [source(d) for d in range(1, 37)]
    good = [row for row in data if row["legal"]]
    bad = [row for row in data if not row["legal"]]
    extracted = []
    extension_checks = 0
    for row in bad:
        cert = extract_certificate(row)
        assert row["d"] % cert["generator"] == 0
        assert (row["d"] // cert["generator"]) % 2 == 1
        for tail in range(1, 20, 2):
            verify_certificate(cert, tail)
            extension_checks += 1
        extracted.append({"source_exponent": row["d"], **cert})
    boundary_checks = 0
    active_internal_masks = 0
    for row in good:
        for q in row["vertices"] - set(row["roots"]):
            n = half_order(q)
            if n is not None and v_p(n, 2) == v_p(row["d"], 2):
                active_internal_masks += 1
        for tail in range(1, 100, 2):
            assert old_boundary_formula(row, tail) == old_boundary_modular(row, tail)
            boundary_checks += 1
    inheritance_checks = 0
    budget_checks = 0
    for upper in good:
        for lower in good:
            d, a = lower["d"], upper["d"]
            if a % d or (a // d) % 2 == 0:
                continue
            assert lower["vertices"] <= upper["vertices"]
            extra = upper["vertices"] - lower["vertices"]
            direct = v_p(a // d, 5) if v_p(d, 2) == 1 else 0
            assert upper["X"] == lower["X"] + direct + sum(v_p(x + 1, 5) for x in extra)
            inheritance_checks += 1
            budget_checks += 1
    pair_cert = collision_certificate((13, 41))
    assert pair_cert["generator"] == 30 and pair_cert["ordinary_witness"] == 7
    verify_certificate(pair_cert)
    square = square_certificate(13)
    assert square["generator"] == 78
    verify_certificate(square)
    promotion = collision_certificate((5449, 109))
    assert half_order(5449) == 454 and half_order(109) == 18
    assert promotion["generator"] == 4086
    assert (5449 + 1) == 2 * 5 ** 2 * 109
    ratio = half_order(109) // gcd(half_order(109), 454)
    assert ratio == 9
    for j in range(13):
        a = 454 * 3 ** j
        assert pow(2, a, 5449) == 5448
        assert (pow(2, a, 109) == 108) == (j >= 2)
        if j >= 2:
            verify_certificate(promotion, 3 ** (j - 2))
    result = {
        "verdict": "PASS",
        "implementation": "independent literature_audit; standard library exact arithmetic",
        "finite_source_range": "1<=d<=36",
        "locally_legal_source_exponents": [row["d"] for row in good],
        "illegal_sources_with_at_most_two_root_certificate": len(extracted),
        "odd_multiple_certificate_modular_checks": extension_checks,
        "exact_old_boundary_checks": boundary_checks,
        "active_internal_promotion_masks_in_complete_legal_bases": active_internal_masks,
        "legal_odd_divisor_inheritance_checks": inheritance_checks,
        "exact_relative_budget_identity_checks": budget_checks,
        "packet_regressions": packet_regressions(data),
        "large_path_control": large_path_control(),
        "illustrative_certificates": [pair_cert, square, promotion],
        "prime_power_promotion_checks": 13,
        "promotion_scope": "Only roots 5449,109 and the explicit row are verified; no claim that the entire source at exponent 454 is legal.",
        "extracted_certificates": extracted,
        "limitations": [
            "Ordinary capacity and charge are necessary conditions, not the full E equation.",
            "No guarantee that every prime-power extension eventually fails.",
            "No finite universal list of obstruction generators is asserted.",
            "Finite modular tests accompany separate universal proofs.",
        ],
    }
    script = Path(__file__)
    result["checker_sha256"] = hashlib.sha256(script.read_bytes()).hexdigest()
    script.with_suffix(".json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "extracted_certificates"}, indent=2))


if __name__ == "__main__":
    main()
