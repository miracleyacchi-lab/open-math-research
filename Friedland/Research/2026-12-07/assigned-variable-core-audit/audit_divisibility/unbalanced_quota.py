"""Exact arithmetic certificate for the independently audited quota menu.

No numerical generic-rank assumption is made. The geometric corank formula
is an explicit upstream hypothesis, and this module eliminates its integer
quota variables exactly.
"""

from dataclasses import dataclass
from random import Random
import json


def ceildiv(n, d):
    assert d > 0
    return -((-n) // d)


def core_dimensions(h, U, z):
    assert h >= 1 and U >= 0 and z >= 0
    J = min(U, z * (2 * h - z - 1)) if z <= h else U
    M = 0 if z == 0 else min(U, 2 * h - 2) if z == 1 else min(2 * U, 2 * z * (h - 1))
    assert 0 <= J <= M
    return J, M


@dataclass(frozen=True)
class Parameters:
    h: int
    U: int
    e: int
    B: int
    q0: int
    q1: int
    L: int
    k: int

    @property
    def V(self):
        return self.q0 * self.L, self.q1 * self.L

    @property
    def K(self):
        return self.q0 * self.k, self.q1 * self.k

    @property
    def X(self):
        return self.U - 2 * self.e * self.B * self.q0, self.U - 2 * self.e * self.B * self.q1


def pair_requirements(p, z, bound):
    """Return (A0, A1, D), or None for a locally infeasible pair."""
    assert 0 <= z <= p.k and bound >= 0
    J, M = core_dimensions(p.h, p.U, z)
    X0, X1 = p.X
    V0, V1 = p.V
    scale = 2 * p.B
    lo0 = max(0, ceildiv(X0 - J - bound, scale))
    lo1 = max(0, ceildiv(X1 - J - bound, scale))
    losum = max(0, ceildiv(X0 + X1 - M - bound, scale))
    D = max(losum, lo0 + lo1)
    if lo0 > V0 or lo1 > V1 or D > V0 + V1:
        return None
    A0, A1 = max(lo0, D - V1), max(lo1, D - V0)
    assert A0 + A1 <= D
    return A0, A1, D


def literal_pair_cap(p, z, T0, T1):
    """Direct original piecewise formula; no lower-bound elimination."""
    J, M = core_dimensions(p.h, p.U, z)
    X0, X1 = p.X
    R0 = max(0, X0 - 2 * p.B * T0)
    R1 = max(0, X1 - 2 * p.B * T1)
    return max(0, R0 + R1 - M, R0 - J, R1 - J)


def pack_direction(quotas, q, L, k):
    if q == 0:
        assert not any(quotas)
        return []
    blocks = [[0] * len(quotas) for _ in range(q)]
    cursor = 0
    for i, quota in enumerate(quotas):
        for _ in range(quota):
            blocks[cursor % q][i] += 1
            cursor += 1
    assert all(max(block, default=0) <= L and sum(block) <= k for block in blocks)
    assert [sum(block[i] for block in blocks) for i in range(len(quotas))] == quotas
    return blocks


def certify(p, types):
    """Produce integer quotas and per-block ownership counts, or return None.

    types is a list of (core_owner_count, allowed_pair_corank).
    The construction exists iff this function returns a certificate.
    """
    if sum(z for z, bound in types) > p.k:
        return None
    req = [pair_requirements(p, z, bound) for z, bound in types]
    if any(item is None for item in req):
        return None
    A0 = sum(item[0] for item in req)
    A1 = sum(item[1] for item in req)
    D = sum(item[2] for item in req)
    K0, K1 = p.K
    if A0 > K0 or A1 > K1 or D > K0 + K1:
        return None
    target0 = max(A0, D - K1)
    left = target0 - A0
    quotas = []
    for lo0, lo1, demand in req:
        extra = min(left, demand - lo1 - lo0)
        T0 = lo0 + extra
        left -= extra
        quotas.append((T0, demand - T0))
    assert left == 0
    V0, V1 = p.V
    assert all(0 <= T0 <= V0 and 0 <= T1 <= V1 for T0, T1 in quotas)
    assert sum(T0 for T0, T1 in quotas) <= K0
    assert sum(T1 for T0, T1 in quotas) <= K1
    assert all(literal_pair_cap(p, z, *quota) <= bound for (z, bound), quota in zip(types, quotas))
    return {
        "quotas": quotas,
        "blocks0": pack_direction([x for x, y in quotas], p.q0, p.L, p.k),
        "blocks1": pack_direction([y for x, y in quotas], p.q1, p.L, p.k),
        "corank_cap": sum(bound for z, bound in types),
    }


def brute_feasible(p, types):
    """Independent finite search using the original cap, not eliminated bounds."""
    if sum(z for z, bound in types) > p.k:
        return False
    V0, V1 = p.V
    K0, K1 = p.K
    states = {(0, 0)}
    for z, bound in types:
        options = [
            (T0, T1)
            for T0 in range(V0 + 1)
            for T1 in range(V1 + 1)
            if literal_pair_cap(p, z, T0, T1) <= bound
        ]
        states = {
            (s0 + t0, s1 + t1)
            for s0, s1 in states for t0, t1 in options
            if s0 + t0 <= K0 and s1 + t1 <= K1
        }
        if not states:
            return False
    return bool(states)


def regression():
    rng = Random(2026120711)
    passed = found = negative_X = zero_blocks = 0
    for _ in range(1500):
        h = rng.randrange(2, 7)
        k = rng.randrange(1, min(8, h * h) + 1)
        U = rng.randrange(h * h - k + 1)
        e, B = rng.randrange(4), rng.randrange(2, 5)
        q0, q1 = rng.randrange(3), rng.randrange(3)
        L = rng.randrange(1, min(h, k, 3) + 1)
        p = Parameters(h, U, e, B, q0, q1, L, k)
        n = rng.randrange(1, 5)
        types = [(rng.randrange(k + 1), rng.randrange(2 * U + 1)) for _ in range(n)]
        certificate = certify(p, types)
        expected = brute_feasible(p, types)
        assert (certificate is not None) == expected, (p, types, certificate, expected)
        passed += 1
        found += int(expected)
        negative_X += int(min(p.X) < 0)
        zero_blocks += int(q0 == 0 or q1 == 0)
    result = {
        "exact_global_feasibility_vs_direct_enumeration": passed,
        "feasible_certificates_with_explicit_packing": found,
        "negative_untruncated_scalar_dimension_controls": negative_X,
        "zero_block_controls": zero_blocks,
        "status": "All checks passed. Geometric upstream hypotheses remain explicit."
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    regression()
