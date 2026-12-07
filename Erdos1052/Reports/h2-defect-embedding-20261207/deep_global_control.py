from fractions import Fraction
from math import isqrt, prod
import json

PATHS = [
    [7, 13, 103, 823, 41149],
    [19, 37, 73, 1459, 2917],
    [31, 61, 487, 9739, 19477, 38953],
    [79, 157, 313, 2503, 20023],
    [127, 2539, 5077],
    [199, 397, 12703],
    [499, 997, 1993],
    [1249, 24979, 49957],
    [1279, 2557, 5113, 40903],
]

def prime_by_trial(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))

labels = [p for path in PATHS for p in path]
assert len(labels) == len(set(labels)) == 37
assert all(prime_by_trial(p) and p % 3 == 1 and p not in (2, 5)
           for p in labels)

rows = []
path_data = []
total_h = total_w = 0
f_total = Fraction(1)
for path in PATHS:
    H = W = 0
    for i, p in enumerate(path):
        child = path[i - 1] if i else 1
        assert (p + 1) % child == 0
        m = (p + 1) // child
        h = w = 0
        while m % 2 == 0:
            h += 1
            m //= 2
        while m % 5 == 0:
            w += 1
            m //= 5
        assert h >= 1 and m == 1
        assert p + 1 == 2**h * 5**w * child
        rows.append({"p": p, "h": h, "w": w,
                     "ordinary_child": None if child == 1 else child})
        H += h
        W += w
    f = prod((Fraction(p + 1, p) for p in path), start=Fraction(1))
    assert f == Fraction(2**H * 5**W, path[-1])
    path_data.append({"labels": path, "H": H, "W": W,
                      "F": str(f)})
    total_h += H
    total_w += W
    f_total *= f

assert (total_h, total_w) == (83, 18)
assert f_total > Fraction(3, 2)
assert Fraction(4, 3) * f_total > 2
assert prime_by_trial(3) and 3 not in labels
# Adding isolated 3 gives H=85,W=18. These smooth budgets do not
# complete the source equations: 13 is supplied twice.
assert pow(5, 18, 13) == 12
assert (103 + 1) % 13 == 0
assert pow(2, 85, 5) != 4  # c=v_5(2^85+1)=0

result = {
    "status": "exact finite counterexample to a proposed local gap",
    "actual_E": False,
    "actual_H2": False,
    "prime_method": "complete trial division",
    "prime_labels": len(labels),
    "paths": path_data,
    "rows": rows,
    "H": total_h,
    "W": total_w,
    "F": str(f_total),
    "F_minus_three_halves": str(f_total - Fraction(3, 2)),
    "with_isolated_3_F": str(Fraction(4, 3) * f_total),
    "with_isolated_3_excess_over_2": str(Fraction(4, 3) * f_total - 2),
    "with_isolated_3_smooth_budget": {"a": 85, "e": 18, "c": 0},
    "explicit_source_failure": "13 divides both 5^18+1 and 103+1",
}
with open("deep_global_control.json", "w") as f:
    json.dump(result, f, ensure_ascii=False, indent=2)
    f.write("\n")
print(json.dumps({k: v for k, v in result.items() if k not in ("rows", "paths")},
                 ensure_ascii=False, indent=2))

