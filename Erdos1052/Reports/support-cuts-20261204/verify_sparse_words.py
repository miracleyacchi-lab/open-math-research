"""Exact controls for SPARSE_TAG_WORDS, including the bounded-valuation projection."""

from fractions import Fraction
from itertools import product
from math import gcd, prod

from verify_order_mass import KNOWN, cyclotomic, divisors, factor


# Coefficients of Phi_{2j}, indexed by ascending degree.
PHI = {1: (1, 1), 3: (1, -1, 1), 5: (1, -1, 1, -1, 1),
       15: (1, 1, 0, -1, -1, -1, 0, 1, 1)}


def tag_factors(g, stride):
    tags = []
    for j in divisors(g):
        tag = sum(c * 2**(stride*i) for i, c in enumerate(PHI[j]))
        assert tag == cyclotomic(2**stride, 2*j)
        tags.append(tag)
    assert prod(tags) == 2**(stride*g)+1
    return tags


def signed_split(s):
    assert s % 2 == 1
    low, high = (2**s+1 + sign*2**((s+1)//2) for sign in (-1, 1))
    assert low > 0 and gcd(low, high) == 1 and low*high == 2**(2*s)+1
    return low, high


def word_coefficients(letters):
    h_total = w_total = offset = 0
    for h, w in letters:  # bottom to top
        assert h >= 1 and w >= 0
        h_total += h
        w_total += w
        offset = 2**h * 5**w * offset + 1
    assert 0 <= offset < 2**h_total*5**w_total
    return h_total, w_total, offset


def known_control(n):
    rows = factor(n)
    arrivals = [p**t+1 for p, t in rows.items()]
    assert prod(arrivals) == 2*n
    for q, exponent in factor(2*n).items():
        assert sum(factor(row).get(q, 0) for row in arrivals) == exponent
    for g in PHI:
        if rows[2] % g == 0:
            tag_factors(g, rows[2]//g)
    if rows[2] % 4 == 2:
        signed_split(rows[2]//2)


def wall_control():
    rows = factor(KNOWN[-1])
    low, high = signed_split(rows[2]//2)
    h, w, u = word_coefficients([(1, 0)])
    apply = lambda z: 2**h * 5**w * z-u
    assert (h, w, u) == (1, 0, 1)
    assert apply(7) == 13 and apply(157) == 313
    assert low == 37*apply(7) and high == 5*109
    assert 2*apply(157) == 5**rows[5]+1
    assert {7, 13, 157, 313, 37, 109} <= set(rows)
    return low, high


# A term represents coefficient * 2^h * y_1^i * y_2^j * v^k.
# Here y_l tracks only the explicit multiplier 5^{W_l}, v tracks 5^e.
# The binary powers inside the calibrated tag are kept as separate terms.
def term(c, h=0, i=0, j=0, k=0):
    return [(Fraction(c), h, i, j, k)]


def multiply(left, right):
    return [(a*b, h+l, i+r, j+s, k+t)
            for a, h, i, j, k in left for b, l, r, s, t in right]


def evaluate(terms, y1, y2, distinguished):
    return sum(c*2**h*y1**i*y2**j*distinguished**k for c, h, i, j, k in terms)


def scaffold(apply, fixed, fork, sources):
    # Type 1 occurs above a fork and below another copy; type 2 also repeats.
    left = apply(0, fork(4, apply(1, fixed(7)), apply(0, fixed(19))))
    right = apply(1, apply(0, fixed(31)))
    return sources(left, right)


def projection_controls():
    words = [[(1, 1)], [(1, 2), (1, 0)]]
    coeffs = [word_coefficients(w) for w in words]
    calibrations = [11, 13]
    tags = [2**h*5**w*b-u for (h, w, u), b in zip(coeffs, calibrations)]
    assert tags == [109, 1297]
    # The common clearing denominator is 3.
    signed_tags = [[(1, 8), (1, 6), (1, 3), (-1, 0)],
                   [(1, 12), (-1, 7), (-1, 6), (-1, 3), (-1, 2), (-1, 0)]]
    expanded_tags = [[(Fraction(sign, 3), h, 0, 0, 0) for sign, h in tag]
                     for tag in signed_tags]
    assert [evaluate(t, 1, 1, 1) for t in expanded_tags] == tags

    def formal(index, z):
        h = coeffs[index][0]
        mult = term(1, h, int(index == 0), int(index == 1))
        return expanded_tags[index] + multiply(mult, z + term(-calibrations[index]))

    poly = scaffold(formal, term, lambda c, l, r: multiply(term(c), multiply(l, r))+term(-1),
                    lambda l, r: multiply(term(2), multiply(l, r))+term(-1))
    equation = poly + term(-1, k=1)
    ys = [5**w for _, w, _ in coeffs]
    e = 17  # independent control input for the distinguished target term
    results = []
    for zero in product((False, True), repeat=2):
        # Retain each true tag. A surviving affine map is evaluated using its
        # original word intercept, independently of the sparse expansion.
        def actual(index, z):
            h, w, u = coeffs[index]
            out = tags[index] if zero[index] else 2**h*5**w*z-u
            assert z >= 1 and out >= 1
            return out

        scalar = scaffold(actual, int, lambda c, l, r: c*l*r-1, lambda l, r: 2*l*r-1)
        assert scalar > 0
        low = [t for t in equation if not t[4] and
               not (zero[0] and t[2]) and not (zero[1] and t[3])]
        specialization = [0 if deleted else y for deleted, y in zip(zero, ys)]
        assert evaluate(low, *ys, 5**e) == evaluate(equation, *specialization, 0) == scalar
        assert all(c.denominator % 5 for c, _, _, _, _ in low)
        if not any(zero):
            assert evaluate(equation, *ys, 5**e) == scalar-5**e
        results.append(scalar)
    return len(equation), results


if __name__ == '__main__':
    for n in KNOWN:
        known_control(n)
    for g in PHI:
        for stride in range(1, 13):
            tag_factors(g, stride)
    for odd in range(1, 40, 2):
        signed_split(odd)
    print('Five exact known controls; 48 cyclotomic tag products for g=1,3,5,15; 20 odd signed splits.')
    print('Wall nonempty word (1,0): tags 7 -> 13, 157 -> 313; binary factors', wall_control())
    term_count, residuals = projection_controls()
    print(f'{term_count} expanded signed terms; truncation residuals in mask order 00,01,10,11: {residuals}')
    print('All four retained-tag specializations equal the projected term sums and are positive.')
