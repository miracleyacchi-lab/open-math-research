"""Exact upper bounds forcing the singleton 3,5 ray in a six-anchor solution."""
from fractions import Fraction as F
from math import prod

from verify_three_runs import prefixes, prime, valid_anchor


def weight(b, min_t=1, missing=(), even_if=()):
    t = min_t
    while (not valid_anchor(b, t) or (b in even_if and t % 2)
           or any(pow(b, t, q) == q-1 for q in missing)):
        t += 1
    stop = (b,)
    for run in prefixes(b):
        if run[-1] in missing:
            break
        stop = run
    return (1+F(1, b**t)) * F(2**(len(stop)-1)*b,stop[-1])


def top(k, excluded=(), **conditions):
    # Any unseen b>501 has F_b<(502/500). Verify this is at most the
    # smallest retained weight, so the finite top list is exhaustive.
    vals = sorted(((weight(b, **conditions), b) for b in range(3, 502, 2)
                   if b not in excluded and prime(b)), reverse=True)
    assert F(502, 500) < vals[k-1][0]
    return vals[:k]


def main():
    lower = F(4096,2049)*F(1530,1532)
    damaged = F(4,3)
    missing5 = top(5, excluded=(5,), missing=(5,))
    outside = top(4, excluded=(3,5))
    restricted = top(4, excluded=(3,5), even_if=(17,19))
    assert [b for _, b in missing5] == [3,7,11,17,31]
    assert [b for _, b in outside] == [7,19,11,17]
    assert [b for _, b in restricted] == [7,11,31,19]
    tests = {
        'absent 5': prod(w for w,b in missing5),
        't3 at least 3': F(56,45)*prod(w for w,b in outside),
        't3=2, 5 child': damaged*prod(w for w,b in restricted),
        'separate 5, t3 at least 2': F(10,9)*F(26,25)*prod(w for w,b in outside[:3]),
        'separate 5, t5 at least 3': damaged*F(126,125)*prod(w for w,b in outside[:3]),
        'separate 5, missing a top-three root': damaged*F(26,25)*outside[0][0]*outside[1][0]*outside[3][0],
    }
    expected = dict((b,w) for w,b in outside[:3])
    for b in expected:
        tests[f'separate 5, t{b} at least 2'] = damaged*F(26,25)*weight(b, min_t=2)*prod(
            w for q,w in expected.items() if q!=b)
    for name, result in tests.items():
        print(name, result)
        assert result < lower
    fixed = damaged*F(26,25)*F(16,13)*F(12,11)
    alternatives = [fixed*F(20,19),fixed*F(40,37),fixed*F(80,73)]
    print('separate 5, final three products', *(str(v) for v in alternatives))
    assert alternatives[0] < lower and 2 < min(alternatives[1:])
    allowed = top(5, excluded=(3,5), even_if=tuple(p for p in range(7,502,2) if p%3==2))
    print('largest other factors under exact v3', allowed)
    assert [b for _,b in allowed] == [7,19,31,43,79]
    no7 = F(8,5)*prod(w for w,b in allowed[1:])
    assert no7 < lower
    seven_repeated = (1+F(1,7**3))*F(14,13)
    assert F(8,5)*seven_repeated*allowed[0+1][0]*allowed[2+1][0]*allowed[3+1][0] < lower
    assert F(8,5)*F(1+F(1,7**3))*prod(w for w,b in allowed[1:4]) < lower
    for b in (19,31):
        other = 19 if b==31 else 31
        assert (F(8,5)*seven_repeated*weight(b, min_t=2)*
                weight(other)*weight(43)) < lower


if __name__ == '__main__':
    main()
