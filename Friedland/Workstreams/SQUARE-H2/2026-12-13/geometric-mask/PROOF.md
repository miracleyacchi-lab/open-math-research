# A binary witness for the cube of side thirteen

Use [the binary construction](../binary-anchors/PROOF.md) with 60 triples in dimension 13. The displayed factors in CheckBin2197 are binary vectors packed with the least significant digit first. They define 2340 derivative rows with 2197 columns. The first 2320 rows suffice. The verifier checks the pivot on each non-skipped row and requires the final set of pivots to cover all 2197 columns.

The geometric mask in Geo.lean is the exact natural number quotient
$$\frac{2^{wm}-1}{2^w-1}.$$
For $w>0$, multiplying the recursively defined mask by the denominator and adding one gives $2^{wm}$ by induction on $m$. Division then proves equality with the recursive expression. The shorter computation avoids storing all partial masks during reduction. All operations are on natural numbers. The reduction in CheckBin2197 uses the kernel.

Further.big2197 applies the previous integral lift and tangent-coordinate equivalence to the actual verified factors. By the checked enumeration Further.locate, each of the previous 94 entries is this cube or a selected member of the remaining 93. The reverse implication uses the old equivalence and index selection. Thus Further.iff_left relates the official square H2 statement to exactly these 93 bounded-grid statements. All have tensor dimension greater than 2197. This is an equivalence with open inputs.

## Verification

In a directory built through Windows, add the four sources here. Build Geo, CheckBin2197, Further and FurtherAudit in that order using the same strict settings. The first two passed individual leanchecker. The last witness and reduction were included in a separate Lean.Environment.replay of LiftTwo, Smaller, Windows and Further after loading the checked prefix and numerical certificates. The three declaration checks in FurtherAudit use only the three standard axioms. No official solution declaration was added.
