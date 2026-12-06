#!/usr/bin/env python3
"""Independent finite review of the source-path dyadic valuation theorem.

Written by the literature_audit subagent without reading the root or other
reviewer's checker.  The target integer is built directly from the forward
recurrence and its valuation is compared with the reverse-recursion prediction.
This is a finite test, not a proof for arbitrary input and not a Lean check.
Only the Python standard library is used.
"""

import hashlib
import itertools
import json
from math import prod
from pathlib import Path


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def reverse_data(q, cofactors, A=1, B=1):
    assert q >= 3 and q % 2 == 1
    assert A >= B >= 1 and A % 2 == B % 2 == 1
    exponents = [0] * len(cofactors)
    sigma = 0
    for i in range(len(cofactors) - 1, -1, -1):
        assert cofactors[i] >= 1 and cofactors[i] % 2 == 1
        shift = v2(A + B)
        exponents[i] = shift
        sigma += shift
        B = (A + B) >> shift
        A *= cofactors[i]
        assert 0 < B <= A and A % 2 == B % 2 == 1
    terminal = A * q - B
    assert terminal > 0 and terminal % 2 == 0
    return exponents, sigma, sigma + v2(terminal), terminal


def forward_endpoint(q, cofactors, exponents):
    p = q
    for c, h in zip(cofactors, exponents):
        assert h >= 1
        p = (p * c << h) - 1
    return p


def predicted_value(exponents, critical, maximum):
    for i in range(len(exponents) - 1, -1, -1):
        if exponents[i] != critical[i]:
            return sum(critical[i + 1:]) + min(exponents[i], critical[i])
    return maximum


def threshold_accepts(exponents, critical, terminal, threshold):
    remaining = threshold
    for i in range(len(exponents) - 1, -1, -1):
        if remaining > critical[i]:
            if exponents[i] != critical[i]:
                return False
            remaining -= critical[i]
        else:
            return exponents[i] >= remaining
    return remaining <= v2(terminal)


def original_suite():
    families = vectors = witnesses = 0
    for q in range(3, 14, 2):
        for m in range(4):
            for cofactors in itertools.product((1, 3, 5, 7, 9), repeat=m):
                critical, sigma, maximum, terminal = reverse_data(q, cofactors)
                endpoint = forward_endpoint(q, cofactors, critical)
                assert endpoint - 1 == (1 << sigma) * terminal
                assert v2(endpoint - 1) == maximum > sigma
                bound = (1 << m) * q * prod(c ** (i + 1) for i, c in enumerate(cofactors))
                assert (1 << maximum) < bound
                for exponents in itertools.product(range(1, 6), repeat=m):
                    actual = v2(forward_endpoint(q, cofactors, exponents) - 1)
                    assert actual == predicted_value(exponents, critical, maximum)
                    assert actual <= maximum
                    assert (actual == maximum) == (tuple(critical) == exponents)
                    vectors += 1
                for value in range(1, sigma + 1):
                    above = 0
                    for i in range(m - 1, -1, -1):
                        if above < value <= above + critical[i]:
                            exponents = critical.copy()
                            contribution = value - above
                            exponents[i] = contribution if contribution < critical[i] else critical[i] + 1
                            assert v2(forward_endpoint(q, cofactors, exponents) - 1) == value
                            witnesses += 1
                            break
                        above += critical[i]
                    else:
                        raise AssertionError("No spectrum witness constructed")
                families += 1
    assert (families, vectors, witnesses) == (936, 97656, 3930)
    return {
        "families": families,
        "tested_h_vectors": vectors,
        "constructed_spectrum_witnesses": witnesses,
        "q": "3,5,7,9,11,13",
        "m": "0..3",
        "C_i": "1,3,5,7,9",
        "h_i": "1..5, plus every critical vector and constructed spectrum witnesses",
        "verdict": "PASS",
    }


def generalized_suite():
    """Small added check for the generalized A,B and exact threshold statements."""
    families = vectors = thresholds = 0
    for A in (1, 3, 5, 7, 9):
        for B in range(1, A + 1, 2):
            for q in (3, 5, 7):
                for m in range(3):
                    for cofactors in itertools.product((1, 3, 5), repeat=m):
                        critical, sigma, maximum, terminal = reverse_data(q, cofactors, A, B)
                        endpoint = forward_endpoint(q, cofactors, critical)
                        assert A * endpoint - B == (1 << sigma) * terminal
                        assert v2(A * endpoint - B) == maximum > sigma
                        bound = (1 << m) * A ** (m + 1) * q * prod(c ** (i + 1) for i, c in enumerate(cofactors))
                        assert (1 << maximum) < bound
                        for exponents in itertools.product(range(1, 5), repeat=m):
                            actual = v2(A * forward_endpoint(q, cofactors, exponents) - B)
                            assert actual == predicted_value(exponents, critical, maximum)
                            assert (actual == maximum) == (tuple(critical) == exponents)
                            for L in range(1, maximum + 3):
                                assert threshold_accepts(exponents, critical, terminal, L) == (actual >= L)
                                thresholds += 1
                            vectors += 1
                        families += 1
    return {
        "families": families,
        "tested_h_vectors": vectors,
        "threshold_comparisons": thresholds,
        "A": "1,3,5,7,9",
        "B": "all positive odd B<=A",
        "q": "3,5,7",
        "m": "0..2",
        "C_i": "1,3,5",
        "h_i": "1..4, plus every critical vector",
        "verdict": "PASS",
    }


def main():
    result = {
        "checker": "ancestor_valuation_review_check.py",
        "implementation": "independent literature_audit subagent implementation; no other checker read or imported",
        "arithmetic": "Python exact integers; direct forward recurrence versus reverse prediction",
        "original_suite": original_suite(),
        "generalized_A_B_and_threshold_suite": generalized_suite(),
        "limitations": [
            "Finite checks only; universal proof is separate.",
            "Does not certify primality or source completion.",
            "No Lean execution.",
        ],
        "verdict": "PASS",
    }
    script = Path(__file__)
    result["checker_sha256"] = hashlib.sha256(script.read_bytes()).hexdigest()
    output = script.with_suffix(".json")
    output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
