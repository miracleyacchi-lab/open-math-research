# Status for the odd density-two entrance

- C: A=13, q₀=37, rank 46 of 46×48 ordinary matrix, all 43 (37+6)
  determinant tests passed exactly in F₆₅₅₃₇. Independent from the search
  heuristic. SHA256 of ordinary rows/kernel/paired tests is
  `bc28cab5e3b177fc767206e2c0549fdde8d2a215ed9ba976730a0788d94b52e5`.
- M+C: actual `Scaled 13 q (2*q+2) 1 (q−11)` for every odd q≥41 by
  the fixed-thirteen-row two-seam widening. q=37 is the finite seed.
  Widening does not cover q=39 and no even-width chart is inferred.
- M+C: `GridSpan` at the literal expected rank for all strict a≥13,
  E=2L+δ, δ≥1 satisfying the strict fee, with neither the old remainder
  disjunction nor an explicit width/count/axis-length hypothesis.
- M+C: at a=13, b≥64, E=2L+2, all strict cases independently of fee.
- O: new finite entrance, two-seam transport and mixed assembly have
  not been Lean-compiled or independently kernel-verified. The official
  checker has not been run. Remaining non-fee/all-H3 work is outside
  these theorems. This package does not mark any PaperInputs field done.
