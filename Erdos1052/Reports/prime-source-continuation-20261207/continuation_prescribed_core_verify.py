"""Standard-library replay of the prescribed-core JSON, with no prime oracle.

This is finite certificate verification, not a proof of H2 or of infinitude.
"""
import json
import math
from collections import Counter
from pathlib import Path

data = json.loads(Path(__file__).with_name(
    "continuation_prescribed_core_check.json").read_text())
certificates = {int(n): c for n, c in data["lucas_certificates"].items()}
proved = set()


def prime(n):
    if n in proved:
        return
    assert n in certificates and n >= 2
    if n == 2:
        proved.add(n)
        return
    cert = certificates[n]
    factors = cert["factors"]
    assert len({q for q, _ in factors}) == len(factors)
    assert math.prod(q ** v for q, v in factors) == n - 1
    for q, v in factors:
        assert 2 <= q < n and v >= 1
        prime(q)
    base = cert["base"]
    assert pow(base, n - 1, n) == 1
    assert all(pow(base, (n - 1) // q, n) != 1 for q, _ in factors)
    proved.add(n)


def factor_product(factors, expected):
    assert len(factors) == len(set(factors))
    assert math.prod(q ** v for q, v in factors.items()) == expected
    for q, v in factors.items():
        assert v >= 1
        prime(q)


def decode(factors):
    return {int(q): int(v) for q, v in factors.items()}


def small_primes(limit):
    return [q for q in range(2, limit + 1)
            if all(q % z for z in range(2, math.isqrt(q) + 1))]


def valuation(n, q):
    v = 0
    while n % q == 0:
        v += 1
        n //= q
    return v


controls = admissible = admissible_three_free = valuation_one = 0
power_filters = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
                 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28,
                 29, 30, 31, 32]

for configuration in data["records"]:
    C = set(configuration["C"])
    B, w, R, t = (configuration[k] for k in ("B", "w", "R", "t"))
    assert C and B >= max(7, max(C)) and w >= 1 and w % 2
    prime(t)
    assert t > B and t % 3 == 2
    assert len(configuration["controls"]) == 5
    for item in configuration["controls"]:
        controls += 1
        p, d, a, J = (item[k] for k in ("p", "d", "a", "J"))
        prime(p)
        assert p > B and p % 8 == 3 and p % 9 == 4
        assert p % configuration["modulus"] == configuration["residue"]
        minus = decode(item["p_minus_one_over_two_factors"])
        jf = decode(item["J_factors"])
        factor_product(minus, (p - 1) // 2)
        factor_product(jf, J)
        assert all(v == 1 for v in minus.values())
        assert all(q > B and v == 1 for q, v in jf.items())
        assert p + 1 == 4 * 5 ** w * R * J
        assert math.gcd(J, R) == 1
        assert valuation(p + 1, 2) == 2 and valuation(p + 1, 5) == w
        assert valuation(p - 1, 3) == 1 and p % t == 2
        assert (p - 1) % (2 * d) == 0 and d % 2 and d % 3
        order_factors = [q for q, _ in certificates[p]["factors"]
                         if (2 * d) % q == 0]
        assert pow(2, 2 * d, p) == 1
        assert all(pow(2, 2 * d // q, p) != 1 for q in order_factors)
        assert all(q > B for q in order_factors if q != 2)
        assert (p - 1) // 2 % d == 0 and d % t
        assert a == (d if d % 3 == 1 else t * d)
        assert a % 6 == 1 and a % 10 != 5 and a % 14 != 7
        assert all(a % (2 ** (r + 1)) != 2 ** r for r in power_filters)
        assert pow(2, a, p) == p - 1
        v1 = pow(2, a, p * p) != p * p - 1
        assert v1 == item["source_valuation_one"]
        valuation_one += v1

        result = item["full_single_root_closure"]
        rows = {int(z): decode(fs) for z, fs in result["rows"].items()}
        assert C <= set(rows) and p in rows
        incoming = Counter({p: 1})
        core_incoming = Counter()
        for z, fs in rows.items():
            prime(z)
            assert z not in (2, 5)
            factor_product(fs, z + 1)
            for q, v in fs.items():
                if q not in (2, 5):
                    assert q in rows and q < z
                    incoming[q] += v
                    if z in C:
                        assert q in C and v == 1
                        core_incoming[q] += v
        assert all(z % 3 == 1 for z in C)
        assert all(v == 1 for v in core_incoming.values())
        roots = C - set(core_incoming)
        assert math.prod(roots) == R
        assert {q for q in rows[p] if q not in (2, 5) and q <= B} == roots
        assert all(rows[p][q] == 1 for q in roots)
        expected_modulus = 8 * 9 * 5 ** (w + 1) * t
        for q in small_primes(B):
            if q < 7:
                continue
            expected_modulus *= q * q if q in roots else q
            if q in roots:
                assert p % (q * q) == q - 1
            else:
                assert p % q == 2
        assert expected_modulus == configuration["modulus"]
        assert p % (5 ** (w + 1)) == 5 ** w - 1

        reachable, pending = set(), [p]
        while pending:
            z = pending.pop()
            if z in reachable:
                continue
            reachable.add(z)
            pending.extend(q for q in rows[z] if q not in (2, 5))
        assert reachable == set(rows)
        collision = {str(q): v for q, v in incoming.items() if v > 1}
        assert collision == result["collisions"]
        valid = all(v == 1 for v in incoming.values())
        three_free = 3 not in rows
        assert result["ordinary_admissible"] == valid
        assert result["three_free"] == three_free
        assert result["size"] == len(rows)
        assert result["H"] == sum(fs.get(2, 0) for fs in rows.values())
        assert result["W"] == sum(fs.get(5, 0) for fs in rows.values())
        admissible += valid
        admissible_three_free += valid and three_free

for n in certificates:
    prime(n)

assert controls == data["controls"] == 25
assert admissible == data["full_closure_admissible"] == 1
assert admissible_three_free == data["full_closure_admissible_and_three_free"] == 1
assert valuation_one == data["source_valuation_one_controls"] == 25
assert len(proved) == data["certified_prime_count"] == 215
assert data["status"] == "PASS"
print(json.dumps({
    "status": "PASS",
    "method": "standard_library_Lucas_certificate_and_exact_integer_replay",
    "controls": controls,
    "certified_primes": len(proved),
    "complete_noncolliding_three_free_single_root_forests": admissible_three_free,
    "scope": "FINITE_LOCAL_CONTROLS_NOT_H2"
}, indent=2))
