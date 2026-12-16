# Formalization boundaries

The source partition is the fixed integrated proof at commit
406860f29b06ae98dba887dbedf753496ea0803d,
Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/PROOF.md.
The article edition is at 37f4689fbf23b8b918bc817741ff5c31f1bd096c.
The following is a dependency map, **not a list of already proved Lean constructions**.

| Target.lean input | Mathematical source |
|---|---|
| firstAxes | FOUR through TWELVE, using the first seven rows of the frozen strict partition |
| largeFirst | FORTYEIGHT, including the previously proved higher cutoffs |
| smallWide | TWELVE integration, axes 13 through 24 at b≥65 |
| early | short-axis and diagonal proofs plus FIRST_GAP, SECOND_GAP, THIRD_GAP, FOURTH_GAP |
| smallDeficit | width-free THIRD |
| smallLower | LOWER and PACKETS31 |
| smallUpper34 | LOWER34 and EXCEPTIONAL_COLUMNS |
| smallUpper35 | UPPER35 and the earlier marked/core record lemmas |
| outer | the full linear-width input for axes 25 through 47 |
| braid | BRAID_WINDOW and its genuine slot-lift construction |
| projective | PROJECTIVE_COVER and PROJECTIVE_RECORD |
| centered | CENTERED |
| upper47 | UPPER47 with the concentration/contact and marked-record proofs |

The complete geometric proof of the upper equality is not a field of
PaperInputs: the official H3Exact is strict. Plateau.lean proves its critical
count and Coverage.lean proves the strict/equality split; its tensor
geometry remains a separate Lean target.

For a minimal cache, from the pinned Mathlib checkout:
```sh
lake exe cache get Mathlib.Combinatorics.Nullstellensatz \
  Mathlib.Algebra.MvPolynomial.Funext \
  Mathlib.LinearAlgebra.Matrix.NonsingularInverse \
  Mathlib.Analysis.Complex.Basic Mathlib.Tactic.Ring \
  Mathlib.Algebra.Order.Floor.Div \
  Mathlib.LinearAlgebra.Quotient.Basic \
  Mathlib.Algebra.BigOperators.Ring.Finset
```
