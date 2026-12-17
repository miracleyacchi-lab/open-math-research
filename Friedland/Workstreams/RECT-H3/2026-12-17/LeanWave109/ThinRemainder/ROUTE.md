# Signed integration and precise remainder

`ThirdThinRoute109.lean` imports the previously checked
`ThirdUnified109` and the new matching adapter. The public theorem
`third_gap_after_thin_matching109` replaces the positive-thin
callback by exactly
`ThirdThinBeyondMatching109 a b s = ThirdThinLeft109 a b s ∧ σ<vL`.
It passes through the negative callback unchanged.

`no_uniform_owner_beyond_matching109` proves that the narrowed
callback cannot use *any* smaller uniform owner count while retaining
the actual matching theorem's budget. `third_thin_wide_not_analytic109`
proves that on the paper's wide branch `a≥3s`, thinness forces
`b≤2a−2`, hence the old `b≥6a` analytic theorem is inapplicable.
The existing WIDE parity proofs or an alternative nonuniform
construction are still needed there. The narrow branch is not closed.

Lean 4.33.1 and the same pinned imports as the main unit:
compile 3.448s / 3,231,036 KiB, replay 11.709s / 2,845,464 KiB.
Standard axioms only. No negative-grid computation or existing
module recompilation was requested or run for this adapter.
