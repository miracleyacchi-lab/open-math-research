# Odd diagonal BOUNDARY: local residual geometry

Input: fixed `BOUNDARY.md` at `406860f29b06ae98dba887dbedf753496ea0803d`, `SOURCE.tsv` pins the exact bytes. The parameter `k` here is `(b−3)/2` in the 2D block, so the quotient has `2k+1=b−2` coordinates. Natural column labels are zero-based; every equation is imposed only on its stated finite range.

## Strict Lean + independent replay passing

- `OddBoundaryInternal137.lean`: the annihilator of all three actual internal arms is exactly a scalar quotient row for each first label, with all internal third coordinates zero. Pairwise nonproportionality is explicit. Proof lifts no abstract hypothetical tangent rows.
- `OddBoundaryPairedSuffix137.lean`: every label after the first five is killed in pairs by the true second-factor arm at a sum of two first basis vectors, on every exterior third basis vector. No limit on the number of pairs or exterior columns.
- `OddBoundaryFiveColumns137.lean`: for the first five rows, exact equivalence between a single three-column chord (two equations, one mark) and two consecutive recurrence equations, at arbitrary width and arbitrary parameter. Derives the exact recurrence solution including the zero parameter.
- `OddBoundaryResidualVectors137.lean`: the normalized residual is actually a solution of all even, odd and chord tests; all five rows are uniquely determined by the final normalized coordinate. Any `2k+1` distinct pencil values give evaluations spanning the complement via the reversed Vandermonde determinant. This last statement is an exact local basis theorem, not a sample finite rank check.

## Scope not yet established

The preceding results do not provide a `GridSpan` witness for arbitrary odd diagonal. They do not yet establish the simultaneous common first/third configuration, the 3D block residual and added-mark injectivity as one theorem, or the final independent representatives in the quotient by the 3D image. They do not apply to positive gap or short-axis branches. No submission/official checker was run. Per-module times and peak memory are recorded in `*.stats` for Lean `4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, using the existing shared memory guard.
