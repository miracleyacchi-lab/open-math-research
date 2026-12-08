# Exact Lean verification scope

2026-12-08 JST. Active module:
`ResearchVerification.Friedland.SparseRootNorm`.
Its source and its `ResearchVerification.lean` import are published in
the same commit.

The module uses the repository's unchanged Lean 4.33.1, Formal Conjectures
revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. It imports polynomial roots and
the tactic library; it introduces no axioms or admitted proofs.

For an arbitrary field K and polynomials A,B in K[X], set

    norm(A,B) = B^2 - X(1-X)A^2.

| Theorem | Statement |
|---|---|
| `norm_ne_zero` | If A or B is nonzero, the norm is nonzero. The proof compares root multiplicities at zero and uses odd/even parity. |
| `eval_norm_eq_zero` | If `2L=a+1`, `t^a+t-1=0`, and `t^L A(t)+B(t)=0`, then the norm vanishes at t. |
| `norm_natDegree_le` | Its natural degree is at most `max(2 deg B,2 deg A+2)`. |
| `sparse_shared_roots_card_le` | A finite set of common roots satisfying the preceding hypotheses has cardinality at most the same bound. |
| `sparse_shared_roots_card_le_twice` | If both natural degrees are less than d, that cardinality is at most `2d`. |

The hypotheses are written explicitly in the Lean source; there is no
assumption that the norm is already nonzero or that the desired root
bound holds. The geometric proof applies the sharper fourth theorem
with `deg A<=d_q`, `deg B<=d_q+3`.

`verify_lean_module.py` records exact commands, exit codes, standard output,
the source hash and the complete static input fingerprint in
`LEAN_LOCAL_CHECKS.json`. It separately runs the strict Lake target build,
direct source compilation with warnings as errors, and kernel replay of
this module. Every one of the five printed theorem axiom dependencies is
contained in `[propext, Classical.choice, Quot.sound]`.

The local full-project cold build was intentionally interrupted while
the same baseline was being checked by hosted CI. It is not reported as
a local full-project success. Full-project build, namespace axiom audit,
and kernel results must be read from the recorded CI run for its exact
revision. This distinction avoids treating a module-only success as a
verification of all active modules.

The following are outside this formalization: the actual radial/mixed
matrix reduction, uniform matrix-rank incidence estimates, Borel fixed
points, transfer to unrestricted cores, width-two stacking, the complete
new tail theorem, and the assigned parent. Their paper proofs and exact
computational controls are recorded separately. No official checker
submission or acceptance is claimed.
