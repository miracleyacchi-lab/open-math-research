#!/usr/bin/env python3
"""Exact checks for the pure-quotient continuation; not an H2 solver.

Fresh standard-library implementation of the complete unique-supply forest
definition used in earlier source probes. No repository audit is imported.
The numerical input bounds below are regression bounds, never hypotheses of
the mathematical theorems. Prior pure-prefix cap computations are not rerun.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import json
import platform


MAX_BITS = 36
SIEVE_LIMIT = 1 << (MAX_BITS // 2)
flags = bytearray(b"\x01") * (SIEVE_LIMIT + 1)
flags[0:2] = b"\x00\x00"
for p in range(2, isqrt(SIEVE_LIMIT) + 1):
    if flags[p]:
        flags[p*p:SIEVE_LIMIT+1:p] = b"\x00" * (
            (SIEVE_LIMIT - p*p) // p + 1)
PRIMES = tuple(p for p in range(2, SIEVE_LIMIT + 1) if flags[p])


@lru_cache(None)
def factor(n):
    """Complete trial division, certified by a sieve through sqrt(2**36)."""
    assert 1 <= n <= 1 << MAX_BITS
    original = n
    out = []
    for p in PRIMES:
        if p*p > n:
            break
        if n % p == 0:
            exponent = 0
            while n % p == 0:
                n //= p
                exponent += 1
            out.append((p, exponent))
    if n > 1:
        out.append((n, 1))
    assert prod(p**e for p, e in out) == original
    return tuple(out)


def closure(source):
    root_factors = dict(factor(source))
    supply = Counter({p: e for p, e in root_factors.items() if p not in (2, 5)})
    pending = list(supply)
    rows = {}
    while pending:
        p = pending.pop()
        if p in rows:
            continue
        row = dict(factor(p + 1))
        rows[p] = row
        for q, exponent in row.items():
            if q not in (2, 5):
                assert q < p
                supply[q] += exponent
                pending.append(q)
    vertices = sorted(rows)
    leaves = [p for p in vertices if not any(q not in (2, 5) for q in rows[p])]
    abundance = prod((F(p+1, p) for p in vertices), start=F(1))
    return {
        "source": source,
        "vertices": vertices,
        "leaves": leaves,
        "H": sum(row.get(2, 0) for row in rows.values()),
        "W": root_factors.get(5, 0) + sum(row.get(5, 0) for row in rows.values()),
        "legal": all(supply[p] == 1 for p in vertices),
        "abundance": abundance,
        "oversupply": {str(p): e for p, e in sorted(supply.items()) if e > 1},
    }


def frac(x):
    return {"numerator": x.numerator, "denominator": x.denominator}


counts = Counter()
C_pure = F(1180591620717411303424, 600933325557896522919)
U0 = F(767725404160, 576249850323)
assert C_pure < 2
assert U0 == F(45760, 36771)*F(256, 243)*F(64, 63)*F(3072, 3071)
assert U0 < F(4, 3)
counts["inherited_constant_identities"] += 3

V = F(256, 243)*F(64, 63)*F(3072, 3071)
case_bounds = {
    "A": F(32, 23)*V,
    "B": F(32, 23)*F(368, 366)*V,
    "C": F(128, 87)*F(64, 63)*F(3072, 3071),
    "D": F(64, 43)*F(5504, 5502)*F(3072, 3071),
}
expected = {
    "A": F(536870912, 360440199),
    "B": F(4294967296, 2867850279),
    "C": F(8388608, 5610717),
    "D": F(4194304, 2816107),
}
assert case_bounds == expected
threshold = F(1024, 683)
assert max(case_bounds.values()) == case_bounds["B"] < threshold
assert threshold-case_bounds["B"] == F(3216022528, 1958741740557)
for name, value in case_bounds.items():
    assert value < threshold
    counts["m1_case_upper_bounds"] += 1

for value in (F(4, 3)*F(8, 7), F(16, 11)*F(32, 31), F(64, 43)*F(128, 127)):
    assert value > F(3, 2)
    counts["forbidden_leaf_product_checks"] += 1
assert F(4, 3)*F(48, 46) == F(32, 23)
assert F(4, 3)*F(12, 11)*F(176, 174) == F(128, 87)
assert F(4, 3)*F(12, 11)*F(44, 43) == F(64, 43)
assert 2*23*31-1 >= 367
assert 2*11*31-1 >= 175
assert 2*43*8191-1 > 5503
counts["path_and_branch_arithmetic"] += 6

assert [p for p in PRIMES if 3 <= p < 47 and p % 3 == 2] == [5, 11, 17, 23, 29, 41]
assert dict(factor(17+1)).get(3) == 2
assert dict(factor(29+1)).get(5) == 1
assert dict(factor(41+1)).get(7) == 1
assert 4*23-1 == 7*13
assert 2*43-1 == 5*17
assert 8*43-1 == 7**3
assert 32*43-1 == 5**3*11
counts["small_label_exclusions"] += 8
for child_residue, required_parity in ((2, 0), (1, 1)):
    for h_parity in (0, 1):
        assert ((pow(2, h_parity, 3)*child_residue-1) % 3 == 1) == (h_parity == required_parity)
        counts["mod3_parent_parity_classes"] += 1

# Independent exact closures in a small input box. The theorem is not inferred
# from absence outside its four admitted local cases.
pure_controls = []
legal_controls = []
for m in range(1, 13):
    for t in range(3, MAX_BITS // m + 1, 2):
        n = m*t
        source, remainder = divmod(2**n+1, 2**m+1)
        assert remainder == 0
        C = closure(source)
        counts["quotients_fully_factored"] += 1
        if not C["legal"]:
            counts["inadmissible_quotients"] += 1
            continue
        counts["ordinary_admissible_quotients"] += 1
        assert source*C["abundance"] == 2**C["H"]*5**C["W"]
        legal_controls.append({"m": m, "t": t, "W": C["W"]})
        if C["W"]:
            continue
        assert C["abundance"] <= C_pure
        assert C["H"] == m*(t-1)
        assert C["abundance"] == (1+F(1, 2**m))/(1+F(1, 2**n))
        if m == 1:
            assert t in (3, 5, 7)
            counts["nonempty_m1_pure_controls"] += 1
        if m == 2:
            assert t == 3
            counts["nonempty_m2_pure_controls"] += 1
        pure_controls.append({"m": m, "t": t, "source": source,
                              "vertices": C["vertices"], "leaves": C["leaves"],
                              "H": C["H"], "F": frac(C["abundance"])})
assert [(x["m"], x["t"]) for x in pure_controls] == [(1, 3), (1, 5), (1, 7), (2, 3)]
C9 = closure((2**9+1)//3)
assert C9["source"] == 171 and not C9["legal"] and C9["oversupply"]["3"] >= 2
counts["t9_source_square_control"] += 1
assert closure(1)["legal"] and closure(1)["vertices"] == []
counts["trivial_t1_control"] += 1

# Additional root-theorem check: b=4 has no pure extension at all. Each factor
# below is an inherited leaf-path cap, not a newly run path search.
b4_envelope = F(8192, 7791)*F(8192, 8127)*F(4096, 4095)*F(49152, 49151)
assert b4_envelope == F(4503599627370496, 4248038789094555)
assert b4_envelope < F(256, 241)
assert F(256, 241)-b4_envelope == F(2130419811916544, 1023777348171787755)
counts["b4_all_leaf_envelope_checks"] += 3


def divisors(n):
    values = [1]
    for p, exponent in factor(n):
        values = [v*p**e for v in values for e in range(exponent+1)]
    return sorted(values)


# Exact combinatorial packet witness. New growth with two odd primes has a
# new divisor of radical size two, independently of all forest realizability.
for u in range(1, 102, 2):
    for t in range(3, 102, 2):
        grown = dict(factor(u*t))
        old = dict(factor(u))
        new = [d for d in divisors(u*t) if u % d]
        even_radical = [d for d in new if len(factor(d)) % 2 == 0]
        if len(grown) >= 2:
            q = next(p for p in grown if grown[p] > old.get(p, 0))
            r = next(p for p in grown if p != q)
            witness = q**(old.get(q, 0)+1)*r
            assert (u*t) % witness == 0 and u % witness != 0
            assert len(factor(witness)) == 2 and witness in even_radical
            counts["new_even_radical_packet_witnesses"] += 1
        else:
            assert not even_radical
            counts["single_prime_axis_controls"] += 1

# Old no-consecutive-pure residue mechanism, checked with the new local
# hypotheses. The algebraic proof, not this finite grid, carries all indices.
for k in range(2, 13):
    b = 2**k
    for q in (p for p in PRIMES if 3 <= p <= 101):
        for j in range(1, 13):
            rejected = []
            for i in (j, j+1):
                M = b*q**i
                bad = M % 3 == 2 or M % 5 == 4 or M % 10 == 6
                if M % 3 == 2:
                    assert (M+1) % 3 == 0 and M+1 > 3
                if M % 5 == 4:
                    assert (M+1) % 5 == 0 and M+1 > 5
                if M % 10 == 6:
                    assert (pow(2, M+2, 11)-3) % 11 == 0
                rejected.append(bad)
            assert any(rejected)
            counts["consecutive_layer_residue_controls"] += 1

result = {
    "status": "PASS",
    "scope": "Exact finite regressions of the proof's algebra and small complete forests; no H2 solution or all-size theorem is inferred from enumeration.",
    "python": platform.python_version(),
    "implementation": "Standard library only; fresh complete-supply closure; no root audit imported.",
    "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    "quotient_regression_box": {"m_min": 1, "m_max": 12, "odd_t_min": 3, "mt_max": MAX_BITS},
    "counts": dict(sorted(counts.items())),
    "m1_case_bounds": {k: frac(v) for k, v in case_bounds.items()},
    "m1_t11_required_F": frac(threshold),
    "m1_exact_separation": frac(threshold-case_bounds["B"]),
    "b4_envelope": frac(b4_envelope),
    "b4_exact_separation": frac(F(256, 241)-b4_envelope),
    "pure_quotient_controls": pure_controls,
    "nonpure_legal_quotient_controls": [x for x in legal_controls if x["W"]],
    "inherited_results_not_rerun": ["pure_prefix_cap M1 finite path-cap certificate", "prime-power-budget Section 2 full path search/history", "archived Lean compilation"],
    "vacuous_regions_in_this_box": ["No pure quotient with m>=3 was found in this finite box; this does not exclude the remaining 4|m general case."],
}
output = Path(__file__).with_suffix(".json")
output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
print(json.dumps({"status": result["status"], "counts": result["counts"],
                  "result": str(output.resolve()), "result_sha256": sha256(output.read_bytes()).hexdigest()}, sort_keys=True))
