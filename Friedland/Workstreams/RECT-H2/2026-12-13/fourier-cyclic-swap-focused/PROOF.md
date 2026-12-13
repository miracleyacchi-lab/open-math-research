# RECT-H2 cyclic swap focused frontier

Canonical paper 2c864453 §2(a); pinned cdf0c916 §2, periodic uncrossing with displacement in [0,m]. Prior draft from iteration 28 is promoted without changing the mathematics. Only the earliest dependent module is activated. FourierCyclicOrder remains a draft.

## Measured evidence
Focused run [49119107174](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49119107174/job/151096072097), commit cb29a04a01fbf51888af8a133a38ecb9310a162c: both modules built with --wfail, independently kernel replayed, five named declarations passed axiom allowlist. Compare cb29a04...ced95c1bf5764f048a5488ff3cad7194a3e1ecfd shows 13 intervening commits and no changed active Lean, root or dependency inputs. The official target definition was reread at e14cfa345c4ce68b585750a8d302e50e45d18b4e. Reduction PR 184372 is open/unmerged and is not an H2 solution.

## Dependency map
- FourierUncrossing.uncross and weighted_cost_lt -> FourierCyclicSwap.swap_descent (finite permutation, periodic correction, two-term sum).
- FourierMinor.cost -> nat_cost_cast -> nat_cost_lt_of_descent -> exists_minimum_no_descent.
- These -> FourierCyclicOrder.unique_minimum -> FourierMinor.det_ne_zero_of_unique_min (remaining draft).
- Hall density and Fourier coordinate transform (cdf0c916 §3) -> free outer rank -> existing CastlingIdentity -> structured rank, long/short and HIGH/LOW repair -> actual-factor realization and common-factor gluing -> finite-grid exact H2.
- Outside-strip residual branches also require completion. No final unconditional claim.

## Verification
The new module is source only at publication. Focused check is restricted to this module; do not label downstream declarations or the full route as certified. Previous exact preflight: 3222 active modules; new root count 3223 by additive source/import update, no intervening active changes. Changed paths are only RECT-H2, root import and route focus; checked package metadata and size budgets; complete local guard execution unavailable. Await measured build diagnostics before activating order. No square or RECT-H3 files touched.
