#!/usr/bin/env python3
"""Exact finite audits for the packet obstruction theorem.

The general statements are proved in PROOF.md. No finite range is a
finiteness assertion. This checker is written independently of the
companion agent's order/extension checker and imports no older checker.
"""
from __future__ import annotations

from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from pathlib import Path
import hashlib
import json
import platform
import sympy as sp

ORDINARY = lambda p: p not in (2, 5)
COUNTS = Counter()


@lru_cache(None)
def factor(n):
    assert 1 <= n < 2**64, ("primality-range", n)
    f = {int(p): int(e) for p, e in sp.factorint(n).items()}
    assert prod(p**e for p, e in f.items()) == n
    assert all(e > 0 and sp.isprime(p) for p, e in f.items())
    return f


def valuation(n, p):
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


@lru_cache(None)
def divs(n):
    return tuple(int(d) for d in sp.divisors(n))


@lru_cache(None)
def closure(source):
    """Take a SET of forced labels, then count actual distinct suppliers.

    Repeated graph visits are not counted as repeated supplier rows.
    Source prime multiplicities and row prime multiplicities are counted.
    """
    sf = factor(source)
    pending = [p for p in sf if ORDINARY(p)]
    vertices = set()
    while pending:
        p = pending.pop()
        if p in vertices:
            continue
        vertices.add(p)
        for q in factor(p + 1):
            if ORDINARY(q):
                assert q < p
                pending.append(q)
    counts = Counter({p: e for p, e in sf.items() if ORDINARY(p)})
    rows = {}
    for p in sorted(vertices):
        rows[p] = factor(p + 1)
        for q, e in rows[p].items():
            if ORDINARY(q):
                counts[q] += e
    assert set(counts) == vertices
    weight = sf.get(5, 0) + sum(rows[p].get(5, 0) for p in vertices)
    return {
        "vertices": frozenset(vertices),
        "roots": frozenset(p for p in sf if ORDINARY(p)),
        "counts": dict(counts),
        "legal": all(v == 1 for v in counts.values()),
        "weight": weight,
        "source_factors": sf,
    }


@lru_cache(None)
def packet(b, d):
    assert b > 0 and b & (b - 1) == 0 and d % 2 == 1
    q = 2 ** (b * d) + 1
    for f in divs(d):
        if f != d:
            lower = packet(b, f)
            assert q % lower == 0
            q //= lower
    return q


def packet_status(b, u, background=frozenset()):
    data = [(d, closure(packet(b, d))) for d in divs(u)]
    unary = [d for d, c in data
             if not c["legal"] or c["vertices"] & background]
    pairs = [(d, f) for (d, c), (f, t) in combinations(data, 2)
             if c["vertices"] & t["vertices"]]
    valid = not unary and not pairs
    return valid, data, unary, pairs


def direct_status(b, u, background=frozenset()):
    c = closure(2 ** (b * u) + 1)
    return c["legal"] and not c["vertices"] & background


def witness(b, u, budget, background=frozenset()):
    valid, data, unary, pairs = packet_status(b, u, background)
    if unary:
        return "unary", (unary[0],)
    if pairs:
        return "pair", pairs[0]
    if sum(c["weight"] for _, c in data) <= budget:
        return None
    chosen, mass = [], 0
    for d, c in data:
        if c["weight"]:
            chosen.append(d)
            mass += c["weight"]
            if mass > budget:
                break
    assert mass > budget and len(chosen) <= budget + 1
    return "budget", tuple(chosen)


def admitted(b, u, budget, background=frozenset()):
    c = closure(2 ** (b * u) + 1)
    return c["legal"] and not c["vertices"] & background and c["weight"] <= budget


def source_index(p):
    order = int(sp.n_order(2, p))
    return order // 2 if order % 2 == 0 else None


def verify_raw_flag_combinations():
    """All subsets of the first <=9 packets, not just divisor families."""
    for b in (1, 2, 4, 8):
        indices = tuple(range(1, min(60 // b, 17) + 1, 2))
        for mask in range(1 << len(indices)):
            ds = tuple(d for i, d in enumerate(indices) if mask >> i & 1)
            cs = [closure(packet(b, d)) for d in ds]
            predicted = (all(c["legal"] for c in cs)
                         and all(not c["vertices"] & t["vertices"]
                                 for c, t in combinations(cs, 2)))
            # Count source multiplicity by adding packet valuations, avoiding
            # constructing a product above the deterministic-primality range.
            vertices = set().union(*(c["vertices"] for c in cs))
            incoming = Counter()
            for c in cs:
                for p, e in c["source_factors"].items():
                    if ORDINARY(p):
                        incoming[p] += e
            for p in vertices:
                for q, e in factor(p + 1).items():
                    if ORDINARY(q):
                        incoming[q] += e
            actual = all(e == 1 for e in incoming.values())
            assert actual == predicted, (b, ds)
            COUNTS["arbitrary_packet_subsets"] += 1
            if not predicted:
                COUNTS["arbitrary_subset_rejections"] += 1


def verify_divisor_families():
    backgrounds = [(None, frozenset())]
    for e in range(1, 13):
        c = closure(5**e + 1)
        if c["legal"]:
            backgrounds.append((e, c["vertices"]))
    rows = []
    x = sp.Symbol("x")
    for a in range(1, 61):
        b = a & -a
        u = a // b
        assert prod(packet(b, d) for d in divs(u)) == 2**a + 1
        assert packet(b, u) == int(sp.cyclotomic_poly(2*b*u, x).subs(x, 2))
        COUNTS["cyclotomic_values"] += 1
        full = closure(2**a + 1)
        ds = [(d, closure(packet(b, d))) for d in divs(u)]
        if full["legal"]:
            assert full["vertices"] == set().union(*(c["vertices"] for _, c in ds))
            assert full["weight"] == sum(c["weight"] for _, c in ds)
            for d, c in ds:
                for p in c["roots"]:
                    assert source_index(p) == b*d, (a, d, p)
                    assert full["source_factors"][p] == 1 and u % p != 0
                    COUNTS["legal_host_exact_order_roots"] += 1
            expected = 1 + valuation(u, 5) if b == 2 else 0
            assert full["source_factors"].get(5, 0) == expected
            COUNTS["legal_binary_sources"] += 1
            rows.append({"a": a, "b": b, "u": u, "X": full["weight"],
                         "roots": sorted(full["roots"]),
                         "vertices": sorted(full["vertices"])})
        for e, background in backgrounds:
            flag, _, _, _ = packet_status(b, u, background)
            assert flag == direct_status(b, u, background)
            COUNTS["divisor_family_background_flags"] += 1
            for budget in range(0, 9):
                cert = witness(b, u, budget, background)
                assert (cert is None) == admitted(b, u, budget, background)
                COUNTS["budget_decisions"] += 1
                if cert is None:
                    continue
                kind, indices = cert
                assert len(indices) <= max(2, budget+1)
                g = lcm(*indices)
                assert u % g == 0
                assert not admitted(b, g, budget, background)
                COUNTS["bounded_support_certificates"] += 1
                COUNTS["certificate_type_" + kind] += 1
                for v in range(g, 60 // b + 1, 2*g):
                    assert not admitted(b, v, budget, background)
                    COUNTS["odd_multiple_inheritance"] += 1
    return backgrounds, rows


def verify_rank_two_sharpness():
    # d=1 at b=2 contributes only 5; d=3 supplies 13->7;
    # d=5 supplies 41->{3,7}. Each single packet is internally legal.
    c3, c5 = closure(packet(2, 3)), closure(packet(2, 5))
    assert c3["legal"] and c5["legal"]
    assert c3["vertices"] & c5["vertices"] == {7}
    assert closure(2**6+1)["legal"] and closure(2**10+1)["legal"]
    assert not closure(2**30+1)["legal"]
    assert packet(2, 3) == 13 and packet(2, 5) == 205
    # Nonprimitive packet warning: single packet d=3 is not primitive,
    # while the full Div(3) host fails through the d=1/d=3 pair.
    assert packet(1, 1) == packet(1, 3) == 3
    assert closure(packet(1, 3))["legal"] and source_index(3) == 1
    assert not closure(2**3+1)["legal"]
    # An extension may be ordinary-admissible by itself and fail solely
    # through the fixed background. Do not conflate the two statements.
    background = closure(13)["vertices"]
    assert direct_status(2, 1, background)
    assert direct_status(2, 3)
    assert not direct_status(2, 3, background)
    COUNTS["background_scope_boundary"] += 1
    return {"pair": {"b": 2, "indices": [3, 5], "lcm": 15,
                     "conflict": 7, "excluded_exponent_odd_multiples_of": 30},
            "nonprimitive_packet": {"b": 1, "d": 3, "Q": 3,
                                     "actual_source_index": 1}}


def verify_packet_valuations():
    for a in range(1, 61):
        b, d = a & -a, a // (a & -a)
        pf = factor(packet(b, d))
        for p in sp.primerange(3, 151):
            p = int(p)
            n = source_index(p)
            expected = 0
            if n is not None and n & -n == b:
                delta = n // b
                if d == delta:
                    modulus = p
                    while pow(2, n, modulus) == modulus - 1:
                        expected += 1
                        modulus *= p
                elif d % delta == 0:
                    t = d // delta
                    while t % p == 0:
                        t //= p
                    if t == 1:
                        expected = 1
            assert pf.get(p, 0) == expected, (b, d, p, expected, pf)
            COUNTS["packet_valuation_formula"] += 1


def verify_prime_extension_boundary():
    records = []
    for a0 in (1, 2, 6, 10, 18, 22):
        base = closure(2**a0 + 1)
        assert base["legal"]
        b = a0 & -a0
        u0 = a0 // b
        # Every odd ell shown is larger than all base source roots.
        ell0 = max([5, *base["roots"]])
        for ell in list(sp.primerange(ell0+1, ell0+65))[:5]:
            ell = int(ell)
            a = a0 * ell
            for p, v in base["source_factors"].items():
                assert pow(2, a, p**v) == p**v-1
                assert pow(2, a, p**(v+1)) != p**(v+1)-1
                COUNTS["preserved_old_source_valuations"] += 1
            # Test ALL source root membership up to a fixed bound by modular
            # arithmetic; no large-source integer or full factorization.
            for p in sp.primerange(3, 1501):
                p = int(p)
                new = pow(2, a, p) == p-1 and pow(2, a0, p) != p-1
                if new:
                    n = source_index(p)
                    assert n is not None and n % (b*ell) == 0
                    assert p >= 2*b*ell+1
                    COUNTS["new_root_order_lower_bounds"] += 1
                COUNTS["prime_extension_modular_prime_tests"] += 1
            # Any finite list of generators not dividing u0 is avoided
            # once ell is coprime to the entire list.
            generators = [g for g in range(1, 80, 2) if u0 % g]
            if all(gcd(ell, g) == 1 for g in generators):
                assert all((u0*ell) % g for g in generators)
                COUNTS["finite_list_survival_examples"] += 1
            records.append({"base_a": a0, "ell": ell, "new_a": a})
    return records


def verify_known_E():
    fixtures = [(2, 1), (6, 1), (18, 4)]
    out = []
    for a, e in fixtures:
        c2, c5 = closure(2**a+1), closure(5**e+1)
        assert c2["legal"] and c5["legal"]
        assert not c2["vertices"] & c5["vertices"]
        ps = c2["vertices"] | c5["vertices"]
        lhs = (2**a+1)*(5**e+1)*prod(p+1 for p in ps)
        rhs = 2**(a+1)*5**e*prod(ps)
        assert lhs == rhs
        X = c2["weight"]
        Y = (5**X).bit_length()-1
        assert 2**Y < 5**X < 2**(Y+1)
        F = prod((Fraction(p+1, p) for p in c2["vertices"]), start=Fraction(1))
        assert (1+Fraction(1, 2**a))*F == Fraction(5**X, 2**Y)
        out.append({"a": a, "e": e, "X": X, "Y": Y,
                    "n": 2**a * 5**e * prod(ps)})
        COUNTS["known_E_controls"] += 1
    return out


def main():
    verify_raw_flag_combinations()
    backgrounds, sources = verify_divisor_families()
    sharp = verify_rank_two_sharpness()
    verify_packet_valuations()
    extensions = verify_prime_extension_boundary()
    known = verify_known_E()
    result = {
        "status": "PASS",
        "scope": "Finite exact audit; universal proof in PROOF.md; H2 OPEN.",
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "primality_scope": "All factored integers <2^64; SymPy isprime checks.",
        "source_range": "1<=a<=60, all dyadic layers; backgrounds 1<=e<=12 when legal.",
        "counts": dict(sorted(COUNTS.items())),
        "legal_background_exponents": [e for e, _ in backgrounds if e is not None],
        "legal_source_controls": sources,
        "sharp_examples": sharp,
        "prime_extension_examples": extensions,
        "known_E": known,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "limitations": [
            "The finite source interval is not a bound for a.",
            "No assertion that packet weights or number of packet labels are uniformly bounded.",
            "The finite-list lemma applies to fixed divisibility certificates, not every use of a finite core.",
            "New roots may have small descendants, including descendants in a fixed old core.",
            "The target H2 and full Erdős #1052 remain open; no Lean execution."
        ],
    }
    Path(__file__).with_name("audit-result.json").write_text(
        json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"status": result["status"], "counts": result["counts"],
                      "legal_background_exponents": result["legal_background_exponents"],
                      "known_E": known}, indent=2))


if __name__ == "__main__":
    main()
