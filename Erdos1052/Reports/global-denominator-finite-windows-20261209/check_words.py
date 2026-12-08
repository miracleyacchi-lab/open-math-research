from fractions import Fraction
from itertools import product
from math import gcd
import json


def language(bits, a):
    previous = None
    for i, bit in enumerate(bits):
        if bit == '1':
            if previous is not None and (i-previous) % 4 != a:
                return False
            previous = i
    return True


def counts_upto(n):
    values = [1, 2, 4, 7]
    for k in range(4, n+1):
        values.append(values[-1] + values[k-4] + 3)
    return values[:n+1]


N = counts_upto(20)
lower, upper = Fraction(11, 8), Fraction(7, 5)
assert lower**4-lower**3-1 == -Fraction(103, 4096)
assert upper**4-upper**3-1 == Fraction(61, 625)
assert all(N[k]+3 <= 4*lower**k for k in range(4))
assert all(k <= 2*lower**k for k in range(4))
assert lower**9 > 16 and upper**2 < 2 and 5**4 > 2**9
assert Fraction(7, 4)**2 > 3
assert 4*upper*Fraction(7, 4)*2 == Fraction(98, 5) < 20
counters = dict(binary_words=0, modular_words=0, modular_starts=0,
                rational_cycles=0, rational_states=0, window_runs=0,
                global_path_states=0)
for k in range(16):
    n1 = n3 = 0
    for w in range(2**k):
        bits = format(w, '0'+str(k)+'b') if k else ''
        n1 += language(bits, 1)
        n3 += language(bits, 3)
        counters['binary_words'] += 1
    assert n1 == N[k] and n3 <= n1


def accepted(word, start):
    state = start
    for h in word:
        state = (pow(2, h, 5)*state-1) % 5
        if state == 0:
            return False
    return True


for n in range(1, 13):
    for word in product((1, 3), repeat=n):
        counters['modular_words'] += 1
        for start in range(1, 5):
            counters['modular_starts'] += 1
            if accepted(word, start):
                runs = 1 + sum(a != b for a, b in zip(word, word[1:]))
                assert runs <= 5
            if len(set(word)) == 2:
                assert not accepted(word*3, start)


def order2(B):
    value, length = 2 % B, 1
    while value != 1:
        value, length = 2*value % B, length+1
    return length


for B in range(3, 202, 2):
    L, k = order2(B), B.bit_length()
    unused = {a for a in range(1, B, 2) if gcd(a, B) == 1}
    while unused:
        initial = a = min(unused)
        heights, H, C = [], 0, 0
        while True:
            unused.remove(a)
            C += 2**H
            value, h = a+B, 0
            while value % 2 == 0:
                value //= 2
                h += 1
            heights.append(h)
            H += h
            a = value
            counters['rational_states'] += 1
            if a == initial:
                break
        counters['rational_cycles'] += 1
        assert H == L and C*B == (2**L-1)*initial
        if L <= N[k]:
            continue
        reverse = list(reversed(heights))
        for offset in range(len(reverse)):
            word = reverse[offset:] + reverse[:offset]
            for start in range(1, 5):
                state, matched, stopped = start, [], False
                for h in word*4:
                    next_state = (pow(2, h, 5)*state-1) % 5
                    if h % 2 == 0 or next_state == 0:
                        stopped = True
                        break
                    matched.append(h)
                    state = next_state
                assert stopped
                groups = []
                for h in matched:
                    if groups and groups[-1][0] == h % 4:
                        groups[-1][1] += h
                    else:
                        groups.append([h % 4, h])
                assert len(groups) <= 5
                for _, height in groups:
                    assert height <= k+N[k]-1
                assert sum(matched) <= 5*k+4*N[k]-4
                counters['window_runs'] += 1


r0, B0, p, x = 281921, 57, 2473, Fraction(1, 57)
R, T, H, W = r0-1, 2*B0, 0, 0
global_states = []
for m, h, w in [(1, 0, 0), (2, 1, 0), (2, 1, 0),
                (20, 2, 1), (32, 5, 0)]:
    if m != 1:
        assert (p+1) % m == 0
        p, x, T = (p+1)//m, (x+1)/m, T*m
        H, W = H+h, W+w
    assert p-x == Fraction(R, T)
    assert x.denominator == T//gcd(R, T)
    if global_states:
        assert x.denominator % global_states[-1]['denominator'] == 0
    global_states.append(dict(p=p, x=str(x), denominator=x.denominator,
                              H=H, W=W))
    counters['global_path_states'] += 1
assert x == Fraction(31, 912) and T == 291840 and p == 1
print(json.dumps(dict(status='all independent checks passed', counts=counters,
                      N_initial=N[:17], global_local_control=global_states,
                      scope='finite arithmetic; not H2 witnesses'), indent=2))
