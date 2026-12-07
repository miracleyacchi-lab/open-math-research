"""Exact fixed-gadget and symbolic checks for WIDTH_ONE_AND_ODD_TAIL_AUDIT.md."""
import sympy as S

U = [((0, 1), (1, 1, 1)), ((1, 1), (1, 1, 0)), ((1, 0), (1, 0, 1))]
V = [((1, 0), (0, 0, 1)), ((1, 1), (0, 1, 0)), ((0, 1), (1, 0, 0))]
rows = [(k, i, j) for k in range(3) for i in range(2) for j in range(2)]
cols = [(t, l, h) for t in ("U", "V") for l in range(3) for h in range(2)]
A = S.Matrix([
    [int(i == h) * U[l][0][j] * U[l][1][k] if t == "U"
     else int(j == h) * V[l][0][i] * V[l][1][k]
     for t, l, h in cols]
    for k, i, j in rows
])
B = A.inv()
assert A.det() == 1
assert all(x.q == 1 for x in B)
assert A * B == S.eye(12) == B * A
print("pair3: 12 x 12; integer determinant +1; integral two-sided inverse")

s, j = S.symbols("s j", integer=True, nonnegative=True)
a, d, g = 2 * s + 1, 2 * s - 1, 2 * s * s - 1
M, D0 = d * g, a * d * d
m, r, u = M + 2 * j, g * g + a * j, S.floor(s / 2)
identities = {
    "odd-width slack": r * (a + 2 * m - 2) - a * m * m - j,
    "even-width slack": (r + s + 1) * (a + 2 * (m + 1) - 2)
        - a * (m + 1) ** 2 - ((D0 + 3) / 2 + 3 * j),
    "width-one capacity surplus": r - s * (m - u)
        - (g * (s - 1) + s * u + j),
}
for name, value in identities.items():
    assert S.expand(value) == 0
    print(name + ": exact symbolic identity verified")

for ss in (3, 4, 5):
    aa, dd, gg = 2 * ss + 1, 2 * ss - 1, 2 * ss * ss - 1
    mm = dd * gg
    print("example", {"a": aa, "threshold": mm, "R_M": gg * gg,
                      "R_M_plus_1": gg * gg + ss + 1})
print("PASS")
