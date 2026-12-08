"""Root controls using scalar-loop columns and reversed-pivot elimination."""
import hashlib
import importlib.util
import json
from pathlib import Path
from random import Random

BASE = Path(__file__).resolve().parent
PRIOR = BASE.parent / "full-proof-audit-and-two-arm-reconciliation/independent_check.py"
SHA = "6a5f0c90e52c05a16c0af100698ca3b76b7ce06dd91958bea504de969820f3c5"
assert hashlib.sha256(PRIOR.read_bytes()).hexdigest() == SHA


def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


literal = module(PRIOR, "literal_independent")
primary = module(BASE / "local-construction/verify.py", "primary_factor_lists")


def construction_control(kind, b, prime):
    if kind == "cells":
        a, c = 4, 2 * b + 2
        raw = primary.cell_points(b)
        selected = lambda p: p["kind"] != "radial"
        expected = a * b * c - b - 1
    else:
        a, c = b, 2 * b + 2
        raw = primary.cycle_points(b)
        for point in raw:
            if point["mixed"] == 0:
                point["x"][b - 2:b] *= 2
        selected = lambda p: True
        expected = a * b * c
    points = [(p["x"].tolist(), p["y"].tolist(), p["z"].tolist()) for p in raw]
    matrix = literal.tangent_columns(a, b, c, points)
    width = a + b + c
    cols = [i * width + j for i, point in enumerate(raw)
            for j in range(width) if j < a or selected(point)]
    actual = literal.rank(matrix[:, cols], prime)
    assert actual == expected, (kind, b, prime, actual, expected)
    return {"kind": kind, "a": a, "b": b, "c": c, "prime": prime,
            "rank": actual, "expected_rank": expected,
            "integer_factor_hash": primary.digest(raw)}


def support_control(a, degree, prime):
    b, c, r, s = 2 * a - 1, 3 * a, a * a, a // 2
    rng = Random(246187 + a)
    def vector(d):
        return [rng.randrange(1, 98) for _ in range(d)]
    points = []
    for block in range(s):
        for label in range(b):
            x = [0] * a
            x[2 * block:2 * block + 2] = [1, label + 1]
            points.append((x, vector(b), vector(c)))
    for label in range(s):
        x = [0] * a
        for block in sorted({(label + j) % s for j in range(degree)}):
            x[2 * block:2 * block + 2] = vector(2)
        points.append((x, vector(b), vector(c)))
    assert len(points) == r and degree <= s
    matrix = literal.tangent_columns(a, b, c, points)
    width, ambient, L = a + b + c, a * b * c, b + c - 2
    cols = [i * width + j for i in range(r) for j in range(width)
            if i < r - s or j < a]
    partial = literal.rank(matrix[:, cols], prime)
    actual = literal.rank(matrix, prime)
    assert partial == ambient - s * L
    shortfall = s * max(0, c - 1 - degree * (c - b - 1))
    assert ambient - actual >= shortfall
    return {"kind": "support_capacity", "a": a, "b": b, "c": c, "r": r,
            "mixed_labels": s, "mixed_support_degree": degree, "prime": prime,
            "ambient": ambient, "partial_rank": partial, "full_rank": actual,
            "full_corank": ambient - actual, "proved_corank_lower_bound": shortfall,
            "factors_sha256": hashlib.sha256(json.dumps(points, separators=(",", ":")).encode()).hexdigest(),
            "scope": "degree-three result is a finite control, not a uniform construction" if degree == 3 else "proved fixed-support obstruction"}


def main():
    checks = []
    for prime in (1009, 1013):
        for kind, b in (("cells", 6), ("cells", 8), ("cycle", 6)):
            checks.append(construction_control(kind, b, prime))
        for a, degree in ((4, 2), (6, 2), (6, 3)):
            checks.append(support_control(a, degree, prime))
    report = {"status": "PASS", "literal_controls": len(checks),
              "rank_dependent_retries": 0, "prior_assembler_eliminator_sha256": SHA,
              "same_integer_factors_at_both_primes": True, "checks": checks,
              "full_conjecture_proved": False}
    (BASE / "INDEPENDENT_CHECK.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
