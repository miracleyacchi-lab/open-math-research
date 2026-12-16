# Remove projected rank and tangent cost assumptions

LiftSymmetry28 extends each outsider permutation by the identity on the
selected labels. A generic inclusion of the relabelled lift span in
the original selected span plus the selected radials suffices. The
augmented-matrix identity and common-open lemma then force all intrinsic
projection ranks to agree. No relabelled basis, coefficient transport,
special-fiber invariance, or inference from an uncontrolled rank drop is
used.

TangentFibers28 proves a pointwise inequality for the true pair tangent:
its dimension in the quotient by S plus the number of selected independent
lifts carried by that label is at most a+b−2. The two separate unit
losses are the rescaling kernel of the pair tangent map and the nonzero
radial inside its image. Additional savings count the selected lifts
independently modulo the selected radial space. This also applies with
repeated labels.

SymmetricExit28 combines these results with differentiating the actual
polynomial sections. Under same-label disjointness from outsiders,
StableLifts28, the integer multiplicity bound on w and the PointTest side
inequalities, no_original28 rules out a generic family with dimension r+H,
containing the radials and H+ρ pair lifts independent modulo the selected
radials. No motion, evaluation, individual tangent-cost, full-spark,
projected-rank or global incidence hypothesis is needed. Producing such
a family from arbitrary H3 failure and proving the numerical hypotheses
remain separate matters.

Replay with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
including Mathlib.Algebra.MvPolynomial.PDeriv, and dependencies listed in
INPUT_SHA256 on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
