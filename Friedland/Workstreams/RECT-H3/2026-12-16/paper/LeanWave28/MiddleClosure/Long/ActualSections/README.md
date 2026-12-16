# From actual polynomial sections to the marked-incidence contradiction

The selected-radial dimension bound is automatic on the common open:
all r products are independent by the genuine radial matrix witness,
so the complement of N outsiders spans exactly r−N dimensions. Combine
this with differentiated section equations and the intrinsic exit.

In no_sections28 no evaluation oracle, row transport, full-spark matrix,
abstract outside motion, independent auxiliary section, incidence
assumption or selected-radial dimension hypothesis is needed. The actual
section must still satisfy the polynomial radial/lift equations and, on
a principal open, have dimension r+H with H+ρ lifts independent modulo
the selected radials, tangent quotient dimensions bounded by w, and the
canonical relation projections equiranked. The numerical PointTest and
its displayed side inequalities are still required. This conditional
elimination theorem does not establish that every H3 failure supplies
such a polynomial family or passes these tests.

Anchor cd69133e1512a4adbafcfac56635ecac9f7b588c. Replay with Lean 4.33.1,
mathlib 0df444a360eaa60ab8c11dca51a86af692955474, including
Mathlib.Algebra.MvPolynomial.PDeriv, and compiled project imports
(INPUT_SHA256) on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
