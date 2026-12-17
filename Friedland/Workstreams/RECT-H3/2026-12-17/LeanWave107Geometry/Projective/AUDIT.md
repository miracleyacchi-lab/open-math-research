# Unquotiented genuine record dominance from (P)

**M / Lean.** The preceding simultaneous differential now gives a
nonlinear result: `RectangularH3.Projective.projective_dominant_from_P`.
For the numerical inputs of PROJECTIVE_RECORD (P) and any infinite field,
there are fixed labels and a single invertible selected basis Y such that
every nonzero polynomial on the full record space is nonzero at some
**actual** record in `genuineRecordSet`. The outside owner columns are
products in an invertible basis; the quotient is onto, kills exactly their
span in that basis, and the invertible row changes fix the selected cells.
Neither general position nor arbitrary motion of abstract tangent images
is assumed. The arithmetic three-cut form follows by applying
`dominant_of_record_differential` to `full_record_differential_of_cuts`.

The integrated product curve retains the quadratic term u⊗v when changing
both factors. The frame and gauge curves have invertible constant terms.
The inverse-basis denominator is the actual determinant: its first-order
term cancels in the centered numerator, not by a rank assumption. The
additional nonvanishing gate is the product of both remaining determinants.
The checked PaperArcNormalize87 and PaperDominance57 therefore separate
every nonzero polynomial. The rank conditions all arise at a common chart;
there is no intersection of unrelated charts.

**O:** This is the general full domain *before* killing the k selected
radials (dimension E+k). The final Schur complement descent to E in
PROJECTIVE_RECORD §4 is not asserted in Lean here. Nor does this verify
HIGHER, the scalar cover, GridSpan, a full PaperInputs field, or submission.
Source and dependency references are those of the preceding differential
audit, with the two additional unchanged modules in DEPENDENCIES.tsv.
