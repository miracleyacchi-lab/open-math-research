# Uniform sixth-excess closure

Lean 4.33.1 with the inherited pinned mathlib. All 14 displayed
declarations were accepted with printed dependencies contained in
{propext, Classical.choice, Quot.sound}. This is the ordinary compiler
result, not an independent kernel replay or an official submission.

In RectangularH3.AxisGraph.Many, strict_through_sixth gives
GridSpan a b c (expected a b c) for every Strict a b c with
deficit a b c ≤ L a b + 6; inclusive_through_sixth adds the upper
equality using the existing Boundary.boundary_grid. exact_iff_above_sixth
is a reduction of H3Exact, not a proof of the remaining larger deficits.

The closure for E = L + 6 first dispatches a = 4; otherwise it uses
the narrow-width checks (L ≤ 13), the exact 4×5×7 seed at rank 10
plus a width-two / price-three component (L = 14), the explicit
spatial incidence layouts (L ∈ {15,16,17,23}), and the general
construction for the rest. In particular no fictitious fourteenth
palette place is consumed at L = 14. The finite decidable checks use
kernel reduction. For E ≤ L + 5 the existing Early39Fifth is used.
The argument proves literal grid statements, not only a numerical budget.

With dependencies pinned by DIRECT_SOURCE_SHA256 available on LEAN_PATH:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early45Terminal.olean Early45Terminal.lean

DIRECT_OBJECT_SHA256 records the observed compiled imports and result.
