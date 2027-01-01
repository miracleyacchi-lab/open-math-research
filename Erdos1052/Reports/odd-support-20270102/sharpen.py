"""One more inequality on the same twelve states, without a new search band."""
from continuation import (F, lru_cache, odd_prime, advance, keep, remainder,
                          cap, display, LIMIT)
from verify import coeff, multipliers, up, D

Y, L, T = 4096, 512, 2**23


@lru_cache(None)
def choices(R):
    return sorted(multipliers(R, L))


@lru_cache(None)
def weight(R, q, depth):
    if depth == 0:
        return F(2, q-1)
    best = F(2, L*q-2)
    for k in choices(R):
        p = k*q-1
        if best >= F(2, p-1):
            break
        if odd_prime(p):
            best = max(best, weight(R, p, depth-1))
    return F(1, q)+best


def small_simple(U, R):
    total = F(0)
    for q in U:
        # Any additional ordinary or new factor is at least h.
        h = min([Y]+[p for p in U if p != q])
        best = max(F(2, 2*h*q-2), F(2, L*q-2))
        for k in choices(R):
            p = k*q-1
            if p <= Y:
                continue
            if best >= F(2, p-1):
                break
            if odd_prime(p):
                best = max(best, weight(R, p, 4))
        total += best
    return total


@lru_cache(None)
def small_repeated(R):
    C, _ = coeff(R)
    mass = removed = 0
    for k in multipliers(R, T):
        removed += D // k
        if k-1 > Y and odd_prime(k-1):
            mass += up(weight(R, k-1, 4))
    return F(mass, D)+2*(1+F(2, T))*(C-F(removed, D))


def check(states):
    survivors = set()
    print("tag floor(1e6*gap) floor(1e6*upper) pass")
    for a, b, U, R in states:
        gap = 1-F(a, 2*b)
        C, Cm = coeff(R)
        assert all(p % 3 == 1 for p in U+R)
        assert cap(Y) < 1
        loss = remainder(Y, C, cap(Y))
        assert 2*(C-F(1, 2))+loss+F(2, Y) < 1
        assert 2*Cm+loss+F(1, Y) < 2
        # 3 and 5 cannot divide either exponent at 31,61 in this branch.
        repeated = sum(F(1, q**(7 if q in (31, 61) else 3)) for q in R)
        upper = small_simple(U, R)+small_repeated(R)+repeated+F(3, LIMIT)
        tag = ''.join('1' if b % p == 0 else '*' if p in R else '-'
                      for p in (127, 1951, 3967))
        print(tag, display(gap), display(upper), gap <= upper)
        if gap <= upper:
            survivors.add(tag)
    assert survivors == {'-11', '*11', '*1*'}


if __name__ == '__main__':
    states = [(24, 15, (), (7,)), (192, 105, (7,), ())]
    for j in range(4, 13):
        y = 2**j
        states = [z for s in states for z in advance(s, y//2) if keep(z, y)]
    assert len(states) == 12
    check(states)
    print("OK")
