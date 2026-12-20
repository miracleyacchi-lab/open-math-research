"""Independent integer/rational replay of SHARED_SPINE §3 (not Lean evidence)."""
from fractions import Fraction
triples_expected = {
    (7, 10): (142, [(54, c) for c in range(260, 265)] + [(55, c) for c in range(266, 271)]),
    (7, 11): (223, []),
    (11, 10): (226, [(48, c) for c in range(386, 393)]),
}
m_total = 0
for (a, f), (N, expected) in triples_expected.items():
    n, count, actual = a - 2, 0, []
    d = f + n
    for b in range((3 if a == 7 else 2) * d, (f - 1)**2 - a + 1):
        L = b + n
        E = L + f
        r = a*b - E
        t = min(b // (d+n), b // d - 1)
        k = max(n*t, b - max((t+1)*d, d+(t+1)*f))
        for c in range(L*(r-1)//(E+1) + 1, L*r//E + 1):
            count += 1
            u = Fraction(f, L)
            alpha = 1 - Fraction(L, c)
            if not k*u < (1+u) * (1/alpha + u):
                continue
            actual.append((b,c))
            sigma = r*L - c*E
            for m in range(1, L):
                x = ((r-c)*m - sigma - 1)//(c-L+m)
                assert x < 0 or (x < f and k*m*(f-x) > (E-m-x)*(m+x))
                m_total += 1
    assert count == N and actual == expected
    print((a,f), count, actual)
assert m_total == 977
print(m_total, "movement/Schubert tests, no survivors")
