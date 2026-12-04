"""Verify arbitrary subset congruences used in UNTAGGED_PAIRS.md."""
from itertools import combinations
from math import prod
from random import Random


def verify_case(u, v, h, w, cb, cf):
    s = cb*prod(u)
    t = cf*prod(v)
    checks = 0
    for size in range(1, len(h)+1):
        for subset in combinations(range(len(h)),size):
            outside = [i for i in range(len(h)) if i not in subset]
            a = cf*prod(v[i] for i in outside)
            b = cb*prod(u[i] for i in outside)
            difference = a*s-b*t
            assert difference % 5**min(w[i] for i in subset) == 0
            assert difference % 2**min(h[i] for i in subset) == 0
            checks += 1
    return checks


def main():
    cb, cf = 5*37*109, 2
    assert cb*13 == 2**18+1 and cf*313 == 5**4+1
    assert verify_case([13], [313], [1], [0],cb,cf) == 1
    rng = Random(1052)
    count = 0
    for trial in range(400):
        k = 1+trial % 7
        u, v, hs, ws = [], [], [], []
        for _ in range(k):
            m, intercept, total_h, total_w = 1, 0, 0, 0
            for _ in range(rng.randrange(8)):
                h, w = rng.randrange(1,8),rng.randrange(5)
                multiplier = 2**h*5**w
                m,intercept = multiplier*m, multiplier*intercept+1
                total_h, total_w = total_h+h,total_w+w
            u.append(m*rng.randrange(3,30)-intercept)
            v.append(m*rng.randrange(3,30)-intercept)
            hs.append(total_h)
            ws.append(total_w)
        count += verify_case(u,v,hs,ws,rng.randrange(1,20),rng.randrange(1,20))
    print('Wall nonempty common letter (13→7, 313→157), two exact source products: passed')
    print(f'{count} nonempty cuts of 400 synthetic paired inputs: both divisibilities passed')


if __name__ == '__main__':
    main()
