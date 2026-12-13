# Rectangular H2, existing adjacent seeds and aligned charts

The reference is the unbalanced-chain paper of 2026-12-12, §5 and its cited pole and adjacent-width constructions. The official target is the last H2 of the reduction at blob e14cfa345c4ce68b585750a8d302e50e45d18b4e. With the upstream H2 body, Lean accepted the equality to RectH2.H2Exact by reflexivity. This comparison checks the statement only.

## Adjacent width

The D3 and X32 factors and selected columns are those already present in AdjacentSeeds.lean. For each square integer minor A of order 36 or 18 we stored a base-128 encoding of a right inverse B modulo 101. checkRow computes every entry of a row of AB on the original minor. The row proofs use kernel reduction. unpack_correct transports the integer congruences to the matrix identity over ZMod 101. In particular det A cannot be zero over the integers. The selected columns therefore span over the complex numbers. There is no unverified conversion of a numerical rank into an assumption.

## Aligned branch

PoleQuartic makes the degree coercion explicit. PoleFinitePerturbation proves persistence via continuous determinant after rectangular multiplication, and checks regular evaluations under motion. TriangularPoleInterpolation uses the finite-degree evaluation identity. The two chart files keep the specified high and low coordinates, the fixed evaluations, and the selected simultaneous projection. AlignedSingleProduct uses rank-nullity and the same chart for the kernel tests. No dimension case, sign or rank hypothesis has been removed.

## Evidence and limits

Local Lean 4.33.1 with warningAsError, autoImplicit false and the pinned Mathlib accepted the 12-file adjacent closure and the 42+11 file aligned closure in sections with imports resolved in topological order. Independent leanchecker replay passed for the adjacent group and the last 11 aligned modules as a group. The groups printed 34 and 106 axiom reports respectively. These local group checks do not establish a separate audit of every imported module. CI run 49095574329 independently checked the six previous focused modules and first failed on PoleQuartic. The new focus retests the changed path. Official eligibility still requires proving the residual outside-strip cases and the unbalanced witness in DenseSupportWitness.exact_of_remaining_gates, followed by single-file verification.
