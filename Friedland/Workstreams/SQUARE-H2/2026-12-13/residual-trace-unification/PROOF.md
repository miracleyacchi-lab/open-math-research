# Compact complete arithmetic replay of the adapted-factor windows

Scope: all 107 individual anchors, 231 reduced base templates; actual modular arithmetic, not a complete Lean proof. The local run used the retained adapted-factor implementation and the already audited seeds/weights from source blob 675960de2db4b13e5448a37e5d639615a8862984. It recorded only row-selection codes, column masks and dimensions of the Gaussian elimination operations. All original fixed-mark equations, first-factor inverses, radial rows, mixed rows, and window/group ranks were regenerated. Normalized elimination in F_1009 is used here (not the division-free shrinking-column checker for the standalone radial minors). No rational lifting is needed when combined with the field-polynomial transfer of c39054a72af6faf1711d7d465dad62a3bd765745.

## Remove a redundant rank condition

For a conormal annihilating the original local equations, every valid row combination still annihilates it. After local elimination, any retained rows with zero coefficient on every border variable are necessary equations on the actual common core. Suppose the stacked core equations have zero kernel, and the original local border matrices are injective when the common core is zero. Then the conormal vanishes throughout the covered region. In particular we do **not** need the separate assertion that the retained d residual rows are linearly independent in each template. Nor do we need the converse assertion that every vector satisfying the residual equations extends to a local conormal. The earlier exact rank-d computation is kept as an independent arithmetic regression; its traces are excluded from the new certificate. This removes one entire residual rank test for each of 231 templates, potentially on a very wide matrix. It does not weaken the final required stack rank, the actual point count, or border injectivity.

The adapted quotient elimination proves border injectivity: each first-factor change is invertible, each actual own long arm removes its own factor, the projected radial equations determine the chosen pivot border coordinates in terms of the free border and shared core, and the actual mixed-arm equations determine the remaining free border when their restricted rank is full. It is enough to certify these necessary equations (row combination soundness) and the relevant pivots. The nullspace-basis step only needs a parametrization containing the kernel of the actual marks; conversely preserving the basis under the subsequent admissible diagonal actions is still required.

## Recorded exact checks

- profiles: 107
- templates: 231
- core_checks: 1380
- mixed_checks: 231
- radial_checks: 2807
- windows: 1581
- torus_groups: 691
- total_traces: 8502
- pivot_indices: 102449
- max_trace_cols: 176

The executed local Python/NumPy run passed all 107 profiles in 9.282 seconds and produced a 395932-byte JSON trace artifact, storing no dense matrices or inverses. Wall time is arithmetic producer time, not official Lean checker time. The 82 window profiles have 1581 stages; each stage records departure and pending-row elimination traces, and the actual departure ranks sum to the entire core dimension. The 25 coordinate profiles use 691 ordered-weight groups. The maximum **pivoted prefix** is 176 columns; this is different from the total live window width (232) or the width of the actual residual core. Each row-index sequence is encoded in base row count and accompanied by its pivot-column mask and number of pivots. The same deterministic algorithm is available in generate.py, which imports the already retained adapted-factor replay. This repository copy has not been independently executed in the connector session; the successful local run used its equivalent local version. The generated trace JSON is deliberately not added to the repository: it is reproducible from the prior immutable input seeds. The current Lean modules do not yet validate all these traces or their geometric interpretation.

Required next work: prove a normalized modular replay interface with actual pivot/inverse verification, use the existing WindowKernel row-soundness and triangular-zero theorems for the streaming check, formalize adapted conormal covariance, then use the one integer-polynomial characteristic transfer. No claim of whole H2 or official submission.