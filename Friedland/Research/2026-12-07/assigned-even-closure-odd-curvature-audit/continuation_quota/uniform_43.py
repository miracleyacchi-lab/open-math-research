"""Exact arithmetic certificates for the refined uniform-band construction.

The proof for all s>=43 is separate; this script checks boundary residues
and constructs every quota explicitly. It uses no random Jacobian inference.
"""
from math import ceil
import json


def cdiv(a, b):
    return (a + b - 1) // b


def construct(s, m):
    assert s >= 43 and m >= 2 * s
    d = s - 1
    K = cdiv(s * d * d, m + d)
    e0 = K // s
    assert e0 >= 2
    j = 1 if (m - d + e0 - 1) % 2 == 0 else 2
    assert j <= e0
    h = d - e0 + j
    k = K - s * e0 + s * j
    W, e, H = m - h, d - h, h - 1
    Q, A = h * h - k, h * h - k - e * W
    r = s * (m - d) + K
    S = r * (m + d) - s * m * m
    L = min(h, k, (d - 2 * e) // 2)
    assert 0 <= S < m + d and s <= k < 3 * s
    assert r == cdiv(s * m * m, m + d)
    assert r == s * W + k and s * A == k * (m - 1) - S
    assert 1 <= h <= d and 1 <= k <= h * h and A > 0 and Q > 6 * H
    assert L >= 7 + j and W % 2 == 0
    remainder = k - j * s
    Z = [j + 1] * remainder + [j] * (s - remainder)
    assert sum(Z) == k
    R = [[z * H, z * H] for z in Z]
    offenders = [i for i in range(s) if (R[i][0] - A) % 2]
    for a, b in zip(offenders[0::2], offenders[1::2]):
        R[a][0] += 1
        R[a][1] -= 1
        R[b][0] -= 1
        R[b][1] += 1
    if len(offenders) % 2:
        i = offenders[-1]
        R[i][0] -= 1
        R[i][1] -= 1
    epsilon = len(offenders) % 2
    assert epsilon == S % 2
    q3 = 1 if W % 4 == 2 else 2
    q2 = (W - 6 * q3) // 4
    assert q2 > 0 and 4 * q2 + 6 * q3 == W
    X, Y, actual_R = [], [], []
    for angle in range(2):
        demands = [(A - R[i][angle]) // 2 for i in range(s)]
        assert all((A - R[i][angle]) % 2 == 0 for i in range(s))
        assert min(demands) >= 11
        assert sum(demands) == k * W // 2 - S // 2
        if j == 1 and 2 * k <= 3 * s:
            c = cdiv(3 * q3, 2)
        elif j == 1:
            assert min(demands) >= 15
            c = 2 * q3
        else:
            assert min(demands) >= 22
            c = 3 * q3
        demands[0] += S // 2
        low = [D % 2 for D in demands]
        high = [c + (D - c) % 2 for D in demands]
        target = q3 * k
        assert sum(low) <= target <= sum(high)
        assert (target - sum(low)) % 2 == 0
        y = low[:]
        left = target - sum(y)
        for i in range(s):
            add = min(left, high[i] - y[i])
            assert add % 2 == 0
            y[i] += add
            left -= add
        assert left == 0
        x = [(D - 3 * yy) // 2 for D, yy in zip(demands, y)]
        assert all(2 * xx + 3 * yy == D for xx, yy, D in zip(x, y, demands))
        assert min(x) >= 0 and max(x) <= q2 * L
        assert max(y) <= q3 * L
        assert sum(x) == q2 * k and sum(y) == q3 * k
        rr = [max(0, A - 4 * xx - 6 * yy) for xx, yy in zip(x, y)]
        assert all(rr[i] <= R[i][angle] for i in range(s))
        X.append(x)
        Y.append(y)
        actual_R.append(rr)
    cap = 0
    for i, z in enumerate(Z):
        M = min(Q, 2 * h - 2) if z == 1 else min(2 * Q, 2 * z * H)
        J = min(Q, z * (2 * h - z - 1))
        R0, R1 = actual_R[0][i], actual_R[1][i]
        cap += max(0, R0 + R1 - M, R0 - J, R1 - J)
    assert cap == 0
    return {"s": s, "m": m, "j": j, "q2": q2, "q3": q3,
            "k": k, "L": L, "case": "low" if j == 1 and 2 * k <= 3 * s else "middle" if j == 1 else "high"}


def main():
    cases = {}
    count = 0
    # Six consecutive threshold axes exercise every d mod 6 and both parities.
    # For each, check the complete finite band, not sampled width endpoints.
    for s in range(43, 49):
        d = s - 1
        for m in range(2 * s, d * d // 2 - d + 1):
            result = construct(s, m)
            key = (result["case"], result["q3"])
            cases[key] = cases.get(key, 0) + 1
            count += 1
    print(json.dumps({
        "full_boundary_bands": "s=43..48; 2s<=m<=floor((s-1)^2/2)-(s-1)",
        "explicit_exact_quota_certificates": count,
        "branch_and_q3_counts": {str(key): value for key, value in sorted(cases.items())},
        "status": "PASS; all-dimension conclusion is the analytic proof, not these checks."
    }, sort_keys=True))


if __name__ == "__main__":
    main()
