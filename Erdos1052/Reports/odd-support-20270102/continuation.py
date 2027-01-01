"""Stronger subcase and the constants used in the uniform tail theorem."""
from verify import (F, prod, lru_cache, odd_prime, advance, usable, old, slope,
                    baseline, remainder, TAU, LOCAL, BONUS, display)

MIXED = (0, 2, F(140, 100), F(101, 100), F(173, 100))
SMALL = (3, 5, 7, 13, 103, 487, 823, 991)
OPTIONAL = (127, 1951, 3967)
LIMIT = 1 << 18
CUT = 1 << 15


def check_tail(seed):
    R = baseline(seed, CUT, None)
    slack, C = slope(R, MIXED, 1 << 17)
    E = old(R, MIXED, CUT, 1 << 23) + BONUS + (0 if seed else F(2, 128))
    limit = TAU*(slack-remainder(128, C, TAU))
    loss = 2*C*F(129, 128)*(1/((1-TAU)*(1-F(1, 128)))-1)
    print("tail", seed, len(R), display(limit-E), display(slack-loss))
    assert E < limit and slack-loss > F(1, 32)


@lru_cache(None)
def cap(Y):
    return TAU + sum(F(1, p) for p in baseline(None, CUT, None) if p > Y)


def keep(state, Y):
    A, B, U, R = state
    slack, C = slope(R, LOCAL, 1024)
    if slack-remainder(Y, C, cap(Y)) <= F(1, Y):
        return True
    E = usable(U, R, Y, 64*Y) + old(R, LOCAL, Y, 64*Y) + F(2, LIMIT)
    return 1-F(A, 2*B) <= E + sum(F(1, p**3) for p in R) + F(1, LIMIT)


def patterns():
    # 3,5 simple, 5 already paid by 2^a+1, 7 required by verify.py
    states = [(24, 15, (), (7,)), (192, 105, (7,), ())]
    print("forced Y candidates survivors")
    for j in range(4, 13):
        Y = 1 << j
        trials = [z for s in states for z in advance(s, Y//2)]
        states = [z for z in trials if keep(z, Y)]
        print("forced", Y, len(trials), len(states))
    print("patterns: 1=simple *=repeated -=absent, in order", *OPTIONAL)
    seen = set()
    for A, B, U, R in states:
        ordinary = SMALL+tuple(p for p in OPTIONAL if B % p == 0)
        assert B == prod(ordinary) and A == prod(p+1 for p in ordinary)
        assert {31, 61} <= set(R) <= {31, 61, 127, 1951, 3967}
        assert all(B % p for p in R) and 127 not in ordinary
        tag = ''.join('1' if p in ordinary else '*' if p in R else '-' for p in OPTIONAL)
        assert tag != '---'
        seen.add(tag)
    print(' '.join(sorted(seen)))
    assert len(seen) == len(states) == 12


def factors():
    banned = {
        4: {3: 13, 5: 41, 7: 29, 11: 397, 13: 53, 17: 137, 19: 229, 23: 277},
        31: {3: 7, 5: 41, 7: 11971, 11: 757241, 13: 17863, 17: 103,
             19: 191, 23: 47, 29: 59, 31: 373},
        61: {3: 7, 5: 11, 7: 50689400581, 11: 23, 13: 79}
    }
    for x, data in banned.items():
        for r, q in data.items():
            assert odd_prime(r) and odd_prime(q) and pow(x, r, q) == q-1
            if q in (7, 13, 103):
                # An additional input would collide with an actual simple row.
                parent = {7: 13, 13: 103, 103: 823}[q]
                assert parent != x and (parent+1) % q == 0
            elif q <= 4096:
                assert q not in SMALL+(31, 61)+OPTIONAL
            elif q % 3 == 2:
                assert q != 5
            else:
                assert any((q+1) % d == 0 for d in [11, 17, 41])
        print("forbidden prime divisors for", x, *data)


if __name__ == "__main__":
    print("tail seed count floor(1e6*crossing_margin) floor(1e6*linear_margin)")
    for seed in [None]+[p for p in range(7, 129, 6) if odd_prime(p) and p % 5 == 4]:
        check_tail(seed)
    patterns()
    factors()
    print("OK")
