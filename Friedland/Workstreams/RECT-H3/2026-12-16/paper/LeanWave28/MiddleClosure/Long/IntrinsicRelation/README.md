# Full-spark coefficients chosen after the original marked configuration

Anchor: cd69133e1512a4adbafcfac56635ecac9f7b588c. In any finite dimensional
marked linear space, let S have dimension r+H, let Q≤S account for at least
r−N selected radial dimensions, and take H+ρ selected lifts independent
modulo Q. Define U=Q+span(X). The outside relation space is the kernel of
the map sending coefficients to the outside radial combination modulo U.

Rank-nullity in S/U gives at least ρ dimensions in this canonical relation
space. If the ranks of the projections to any ρ coordinates agree, one
maximal minor first gives surjectivity at one subset, hence at all of them.
For each subset choose a lift of its coordinate basis. Vary these matrices
by a single list of scalar coefficients, shared across all subsets, so the
identity lifts witness nonempty principal opens. Their intersection gives
one full-spark matrix with every column still in the relation space. The
equations of the selected lifts are recovered from that membership, not
independently assumed.

This result concerns the algebraic selection and not the construction of
the moving tangent lifts or the pointwise numerical exit in every format.
**Replay.** Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Earlier dependencies: Wave26 TowerOmission26, BlockBudget26, EvalAnnihilator26, CutParameter26, CutProducts26; earlier FortyEightProducts, FortyEightBlockRank, FortyEightRowMinor, FortyEightPlaneChart, FortyEightOwnerLabels and their transitive prerequisites. With these, mathlib and this packet on LEAN_PATH, run:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3350 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
Standard axioms only. BINARY_SHA256 records local build outputs, not a portability requirement. No separate leanchecker pass is claimed.
