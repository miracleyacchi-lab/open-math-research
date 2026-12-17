# RECT-H3: maximal-rank kernel motion on original coordinates

Local Lean 4.33.1 compilation and compiler axiom audit; pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, one guarded compiler process at a time (-M3350 -j1 -DwarningAsError=true). Build against the previous verified branch. Compile PaperRankMinor85 before PaperPivotPartition85; PaperPivotPartition85 and PaperBlockRank85 before PaperRankJet85; then PaperGaleMaxLift85 followed by PaperGaleMotionRank85. Some Hall imports use the existing pinned Hall overlay.

- `PaperRankMinor85`: Every finite rectangular matrix has a square minor of its own rank with nonzero determinant, including the empty rank-zero case.
- `PaperPivotPartition85`: Selected pivot indices and the genuine complements give actual physical row and column equivalences and the corresponding nonzero top block.
- `PaperBlockRank85`: A four-block expression and the original concatenated matrix have exactly equal ranks in their transported coordinates.
- `PaperRankJet85`: At genuine maximal rank along an affine line, every initial kernel vector has a derivative in the original coordinates.
- `PaperGaleMaxLift85`: Apply the maximal-rank kernel motion to the actual fixed-mark Gale matrix, proving its range contains all right-hand sides supported on the span of the chosen kernel word.
- `PaperGaleMotionRank85`: At a maximal-rank coefficient array, the genuine projected lift rank satisfies rank + cp = nullity + Rw under the uniform intersection dimensions. The supported-range condition is proved, not assumed.
- `PaperAugmented85`: A literal one-owner matrix with radial columns and both true off-center tangent arms specializes to the identity; its determinant polynomial is nonzero.
- `CenteredBasis85`: An explicit coordinate certificate for actual supported rows fills the verified joint receiver span.
- `OuterNearReceiverFrame59`: A test on a common frame in the owner annihilator implies onto for the actual corrected receiver map.
- `EarlyLeafIncidence61`: Bound physical leaf exclusions both by sender and by target.

The scope of each result is stated above. The remaining SIX work is to establish the geometric generic-contact and movement-of-support arguments, not merely the fixed-mark projection dimension, and to connect the result to the incidence bound and nodal closure. No full additional PaperInputs field, full H3 proof, or official checker acceptance is claimed.
