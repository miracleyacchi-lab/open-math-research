# SIX_ONE/G49A: actual interpolation and cyclic-bin proof components

Sources are the pinned mathematical manuscripts in `SOURCES.tsv`. This
packet extends the verified G49A §1.1 coefficient formulas of
`SixOneBinExact132`; it does not change/recheck that saved source.

- `SixOneVandermonde133`: realizes the actual polynomial-part basis from
  the knot product, verifies the truncated recurrence at the last position,
  proves the upper-triangular coefficient matrix has unit determinant, and
  constructs the actual sum-zero extraction weights via the invertible
  Vandermonde matrix. `actual_completed_bin_window` consequently applies
  without abstract recurrence or extraction assumptions.
- `SixOneBinDivisibility133`: from the exact corank-one image tests at
  distinct roots, proves the vector polynomial really has the form
  (f=Hg) using adjugate and pairwise coprime linear factors; proves the
  converse.
- `SixOneBinDegree133`: proves the G49A §1.2 degree bounds for cyclic
  sparse columns without assuming absence of cancellation. Proves the
  vanishing result for a bin no wider than all its exponents.
- `SixOneCycleImage133`: a nonzero **actual** left null row of one
  cyclic block is sufficient for its exact image condition; the proof
  solves the rows away from the anchor and the last row follows.

- `SixOneCycleMatrix133`: defines the actual sparse weighted permutation
  matrix and applies the cyclic degree result to its exact matrix product.

The determinant factorization into simple roots on the specified weighted
cyclic permutation, realization/combination of null rows on its cycles,
incoming/outgoing split-cut support induction for the complete ranks, and
common genuine-point/limit assembly are not claimed. These are Lean
components, not a full odd recipient, not a GridSpan proof.

The checked receipt is the manifest and independent kernel outputs. Replay
with `bash run.sh` followed by the desired module names, with the existing
`SixOneBinExact132` cache and pinned Lean/Mathlib tools.
