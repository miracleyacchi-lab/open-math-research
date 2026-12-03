"""Exact upper bounds forcing the singleton 3,5 ray in a six-anchor solution."""
from fractions import Fraction as F
from math import prod

from itertools import product

from verify_five_mid_exponents import solve, geometric_factor
from verify_three_runs import prefixes, prime, valid_anchor, v_two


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
    assert F(8,5)*seven_repeated*allowed[1][0]*allowed[3][0]*allowed[4][0] < lower
    assert F(8,5)*(1+F(1,7**3))*prod(w for w,b in allowed[1:4]) < lower
    for b in (19,31):
        other = 19 if b==31 else 31
        assert (F(8,5)*seven_repeated*weight(b, min_t=2)*
                weight(other)*weight(43)) < lower

    before_y = F(8,5)*seven_repeated*weight(19)*weight(31)
    y_cutoff = 1+2*before_y/(lower-before_y)
    assert 420 < y_cutoff < 421
    assert before_y*(1+F(1,17**2)) < lower
    h_y = max(v_two(y+1)+len(run)-1 for y in range(11,421,2)
              if prime(y) for run in prefixes(y))
    assert h_y == 7
    assert all((2**a+1)%p == 0 for a,p in [(12,17),(20,17),(24,257)])
    assert prime(65537) and 2**16+1 == 65537
    cases = exact = 0
    for y in range(11,421,2):
        if not prime(y) or y in (13,19,31):
            continue
        for r19, r31, ry in product(prefixes(19), prefixes(31), prefixes(y)):
            fixed = {3,5,7,13,65537,*r19,*r31}
            if fixed.intersection(ry):
                continue
            base = F(8,5)*F(14,13)*F(20,19)*geometric_factor(r19)
            base *= F(32,31)*geometric_factor(r31)*geometric_factor(ry)
            cases += 1
            for assignment in solve(base,(7,y,65537),F(2*65536,65537)):
                if dict(assignment)[7] >= 3:
                    print('unexpected solution',y,r19,r31,ry,assignment)
                    exact += 1
    print('t7 at least 3: a=16 geometries',cases,'exact candidates',exact)
    assert exact == 0


if __name__ == '__main__':
    main()
