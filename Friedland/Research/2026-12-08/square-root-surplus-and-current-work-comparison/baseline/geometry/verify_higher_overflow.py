"""Exact controls for the actual interpolation functional in Q[t]/(t^a+t-1).

The moments are computed independently using the remainder recurrence for
P_t(X)=Q_a(X)/(X-t), not the proposed high-moment closed formulas.  No floating
point approximations or finite-field specialization occur in these controls.
The accompanying written proof, not this finite range, establishes uniformity.
"""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = HERE / "sources/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md"
if not SOURCE.is_file():
    SOURCE = ROOT / "continuation/boundary/sources/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md"
SOURCE_BLOB = "02fe959a108b774e65d0322438464e2f3eaacc64"


def source_blob(path):
    raw = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def reduce_poly(poly, a):
    ans = {d: c for d, c in poly.items() if c}
    while ans and max(ans) >= a:
        d = max(ans)
        c = ans.pop(d)
        for e, v in ((d-a, c), (d-a+1, -c)):
            ans[e] = ans.get(e, 0) + v
            if not ans[e]:
                del ans[e]
    return ans


def add(poly, other, multiplier=1):
    for d, c in other.items():
        poly[d] = poly.get(d, 0) + multiplier*c
        if not poly[d]:
            del poly[d]


def shifted(poly, shift, a):
    return reduce_poly({d+shift: c for d, c in poly.items()}, a)


def actual_moments(s):
    """Use P_t(X)=sum_{r=0}^{a-1} t^r X^(a-1-r)+1 to reduce X^n."""
    a = 2*s+1
    moments = []
    for d in range(a-1):
        if d == 0:
            moments.append({0: 1})
        elif d == 1:
            moments.append({1: -1})
        elif d <= s:
            moments.append({})
        else:
            moments.append({d: (-1)**(d-s-1)})
    for d in range(a-1, 3*s-1):
        value = {}
        for r in range(1, a):
            add(value, shifted(moments[d-r], r, a), -1)
        add(value, moments[d-a+1], -1)
        moments.append(reduce_poly(value, a))
    return moments


def actual_product(p, L, moments, a):
    N = p+L-2
    value = {}
    for d in range(N+1):
        c = min(d+1, p, L, N-d+1)
        add(value, shifted(moments[d], N-d, a), c)
    return reduce_poly(value, a)


def check_size(s):
    a = 2*s+1
    moments = actual_moments(s)
    assert moments[a-1] == ({0: -1, a-1: -1} if s % 2 == 0 else {0: -1})
    assert moments[a] == {0: 1, 1: 1}
    if a+1 < len(moments):
        assert moments[a+1] == {1: -1}
    assert all(not moments[d] for d in range(a+2, len(moments)))
    counts = {"below_overflow": 0, "first_overflow": 0, "higher_overflow": 0, "star_products": 0}
    for b in range(s-1):
        p = s+1+b
        for L in range(3, s+2):
            N = p+L-2
            c = (L+(b % 2))//2-1
            if N <= a-2:
                expected = {N: c} if c else {}
                category = "below_overflow"
            elif N == a-1:
                expected = {0: -1}
                high_c = c-(s % 2)
                if high_c:
                    expected[N] = high_c
                category = "first_overflow"
            else:
                high_c = s//2-b//2
                assert high_c > 0
                expected = reduce_poly({N: high_c}, a)
                category = "higher_overflow"
            actual = actual_product(p, L, moments, a)
            assert actual == expected, (s, b, L, actual, expected)
            counts[category] += 1
    for L in range(3, s):
        actual = actual_product(3, L, moments, a)
        expected = {L+1: -1}
        assert actual == expected, (s, "star", L, actual, expected)
        counts["star_products"] += 1
    encoded = json.dumps(moments, sort_keys=True, separators=(",", ":")).encode()
    return {"s": s, "a": a, "max_degree": 3*s-2, "moment_sha256": hashlib.sha256(encoded).hexdigest(), **counts}


def main():
    assert source_blob(SOURCE) == SOURCE_BLOB
    records = [check_size(s) for s in range(4, 41)]
    totals = {key: sum(r[key] for r in records) for key in ("below_overflow", "first_overflow", "higher_overflow", "star_products")}
    result = {
        "scope": "Finite exact controls; the accompanying proof establishes all dimensions",
        "coefficient_ring": "Q[t]/(t^a+t-1)",
        "source_git_blob": SOURCE_BLOB,
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "range": {"s_min": 4, "s_max": 40, "a_min": 9, "a_max": 81},
        "totals": totals,
        "records": records,
    }
    (HERE / "HIGHER_OVERFLOW_CHECKS.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": "all exact identities verified", "range": result["range"], "totals": totals}))


if __name__ == "__main__":
    main()
