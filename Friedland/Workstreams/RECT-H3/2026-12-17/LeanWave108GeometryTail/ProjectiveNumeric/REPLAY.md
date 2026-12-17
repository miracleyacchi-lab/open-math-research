# PROJECTIVE_RECORD §4: realized exterior and selected products after descent

Exact paper source: `Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/PROJECTIVE_RECORD.md`,
Git blob `292c18ff2539a6476984906e4167914aa990cbb1`. This uses the immediate
pre-radial differential and nonlinear-dominance packets. The two radial-core modules are included here.

`allowed_preserve_marked` proves the simultaneous row gauge fixes each
selected rank-one radial, not merely the span. `descent_is_genuine`
composes the actual outside quotient with the surjective radial
projection. The composite kernel is precisely the sums of a vector
supported on outside owner columns in their actual invertible product
basis and a linear combination of the selected product columns. Both
containments are proved. The final record equals the restriction of
this composite quotient composed with the very same row gauge, on the
marked domain with the selected radials removed.
`descended_record_dense` states density of those genuine records
against every nonzero multivariate polynomial over any infinite field.
The numeric endpoints `projective_record_after_radials_of_P` and `projective_record_after_radials_of_cuts` compose the previous exact hypotheses with this descent. The realized target has exactly E coordinates, and the outside owner count is ab-E-k.

`BUILD_ORDER` gives local source order;
`DEPENDENCIES.tsv` supplies source and transitive closure hashes.
Reachable prior projective files are frozen as indicated.
Recheck the four new modules over those pinned imports:
```sh
lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean
leanchecker -v MODULE
```
Lean 4.33.1, receipts in `VERIFY.tsv`. Replay is against cached
dependencies, not the official Left to Solve checker. Axiom audit has
only propext, Classical.choice, Quot.sound.

This closes the realized E+k→E geometry of PROJECTIVE_RECORD. It does
not prove the later HIGHER generic defect incidence and cross-cost
bounds, PROJECTIVE_COVER's rational inequality cover, GridSpan,
a complete PaperInputs field, or official H3.
