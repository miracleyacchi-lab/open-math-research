"""Exact fixed-e defect controls; not a proof of finiteness or asymptotics."""
from fractions import Fraction
from math import prod, gcd
from pathlib import Path
import hashlib
import json


def factors(n):
    result = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def forest(base, exponent):
    todo = [p for p in factors(base ** exponent + 1) if p not in (2, 5)]
    result = set()
    while todo:
        p = todo.pop()
        assert p not in result
        result.add(p)
        row = factors(p + 1)
        for q, power in row.items():
            if q not in (2, 5):
                assert power == 1 and q < p
                todo.append(q)
    return result


def abundance(s):
    return prod((Fraction(p + 1, p) for p in s), start=Fraction(1))


def charge(s, base):
    return sum(factors(p + 1).get(base, 0) for p in s)


def roots(s):
    children = {q for p in s for q in factors(p + 1) if q in s}
    return s - children


def main():
    controls = [(2, 1), (6, 1), (18, 4)]
    data = []
    for a, e in controls:
        d2, d5 = forest(2, a), forest(5, e)
        assert not d2 & d5
        p = d2 | d5
        assert (2 ** a + 1) * (5 ** e + 1) * prod(q + 1 for q in p) == 2 ** (a + 1) * 5 ** e * prod(p)
        assert e < 41
        data.append((a, e, d2, d5))
    pairs = []
    for a, e, d2, d5 in data:
        for ap, ep, d2p, d5p in data:
            if e != ep or a > ap:
                continue
            assert d5 == d5p
            i, u, v = d2 & d2p, d2 - d2p, d2p - d2
            x = e - charge(d5, 5)
            y = charge(d5, 2)
            k, cap_k, r = y + charge(i, 2), x - charge(i, 5), prod(roots(i))
            delta = 5 ** cap_k * r - 2 ** k
            assert delta >= 1 and delta % 2 == 1 and k <= a <= ap
            j = 1 + (2 ** a + 1) * (abundance(u) - 1)
            jp = 1 + (2 ** ap + 1) * (abundance(v) - 1)
            assert j.denominator == jp.denominator == 1
            j, jp = j.numerator, jp.numerator
            assert j == 2 ** (a - k) * delta
            assert jp == 2 ** (ap - k) * delta
            assert jp == 2 ** (ap - a) * j
            assert gcd(2 ** a + j, 2 ** ap + jp) == 2 ** a + j
            assert Fraction(delta, 2 ** k) == Fraction(5 ** x, 2 ** y) / abundance(i) - 1
            la_argument = 1 + 2 ** a * (abundance(u) - 1)
            assert Fraction(j * 2 ** a, 2 ** a + 1) <= la_argument <= j
            pairs.append({"a": a, "a_prime": ap, "e": e, "k": k,
                          "cross_residual": cap_k, "root_product": r,
                          "defect": delta, "J": j, "J_prime": jp,
                          "shifted_gcd": gcd(2 ** a + j, 2 ** ap + jp)})
    result = {"status": "PASS", "actual_E_controls": len(data),
              "fixed_e_unordered_pairs_including_diagonal": len(pairs),
              "nonidentical_fixed_e_pairs": sum(p["a"] != p["a_prime"] for p in pairs),
              "h2_controls": 0, "pairs": pairs,
              "scope": "Exact identities only; not a proof of asymptotics or finiteness",
              "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
