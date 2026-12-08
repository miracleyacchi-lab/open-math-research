#!/usr/bin/env python3
"""Finite exact controls of the full nu1 five-sevenths paper theorem."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
checked = set()
cases = Counter()


def verify(a, gamma):
    if (a, gamma) in checked:
        return
    checked.add((a, gamma))
    assert a >= 97 and a % 2 == 1 and gamma > 0
    assert (a+gamma) % 4 == 0 and 7*gamma <= 5*a
    s=(a-1)//2
    rho=s-1
    k=(a+gamma)//4
    delta=a-k
    assert gamma < a-2 == 2*rho+1 and gamma < 2*delta+1
    assert k < s and k <= a and k-1 <= (s-1)**2
    assert a*s*s-k*(a+2*s-2) >= s*(2*s-1)*(s-1) > 2*s > gamma
    if 5*gamma <= 3*a:
        assert gamma <= delta
        cases["inherited_full_cap"] += 1
        return

    assert gamma > delta and gamma >= rho-1
    ell=gamma-rho+2
    c_rho=2*rho-rho//2-1
    assert gamma < c_rho
    assert Fraction(c_rho-gamma) >= Fraction(rho-44, 14) > 0
    assert 3*ell-1 < a and max(3*ell-1, 4) < a
    assert Fraction(3*ell-1) <= Fraction(9*rho+80, 7) < a
    assert ell <= delta
    assert Fraction(delta-ell) >= Fraction(5*(a-gamma)-14, 4) > 0
    assert a+gamma-1 < 4*k
    assert gamma+ell+6 < 3*k
    assert gamma-1 < 2*k
    assert 2*ell+7 < 2*k
    assert ell+3 < k
    assert Fraction(3*k-(gamma+ell+6)) >= Fraction(5*(a-gamma)-38, 4) > 0
    assert Fraction(2*k-(2*ell+7)) >= Fraction(3*(a-gamma)-28, 2) > 0
    assert Fraction(k-(ell+3)) >= Fraction(3*(a-gamma)-26, 4) > 0

    # Every star-stripe slot and exceptional-source transversality gate.
    t=gamma-rho
    assert 1 <= t <= rho-1
    assert t+3 <= s+1
    assert a+t-1 <= 3*s-2
    assert 3*t-1 < a

    B=(a-gamma)//2
    d=(5*gamma-3*a)//4
    assert d == gamma-delta and 1 <= d <= B
    five=B-d
    seven=d
    assert 5*five+7*seven == a
    assert 3*five+5*seven == gamma
    assert 3*five+4*seven == delta
    assert 2*five+3*seven == k
    assert d <= B < Fraction(a, 5) <= rho-2
    assert d < k
    if five == 0:
        assert 7*gamma == 5*a
        cases["new_cap_all_seven_blocks"] += 1
    else:
        cases["new_cap_five_and_seven_blocks"] += 1


for a in range(97, 2002, 2):
    G=4*(3*a//7)-a
    for gamma in range((-a) % 4, G+1, 4):
        verify(a, gamma)

endpoints=0
for a in range(97, 100002, 2):
    K=3*a//7
    G=4*K-a
    assert G > 0 and 7*G <= 5*a < 7*(G+4)
    assert K == (a+G)//4
    for gamma in (G, G-4, G-8, 4*(2*a//5)-a, 4*(2*a//5+1)-a):
        if gamma > 0 and gamma <= G:
            verify(a, gamma)
    endpoints += 1

report = {
    "status": "PASS",
    "scope": "Finite exact incidence-margin, source, block-count and endpoint controls; the arbitrary-dimensional theorem is the paper proof.",
    "proof_sha256": sha256((HERE/"FULL_NU1_FIVE_SEVENTHS_CAP.md").read_bytes()).hexdigest(),
    "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    "parameter_cases": len(checked),
    "endpoint_dimensions": endpoints,
    "cases": dict(sorted(cases.items())),
}
(HERE/"NU1_CAP_CHECKS.json").write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps(report, indent=2))
