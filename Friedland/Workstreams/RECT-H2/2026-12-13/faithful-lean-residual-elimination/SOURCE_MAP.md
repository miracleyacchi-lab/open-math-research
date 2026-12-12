# RECT-H2 — actual residual elimination

Original source: 206ad431a75f4703acdeecdc1884b18822918bd3 §§3.1–3.2 and canonical unbalanced H2 paper §5. This is the already-written argument for the paired Laurent residual stage, not the later unbalanced secondary rank theorem.

- `ResidualFactorization.actual_factorization`: M = A_L X B_R^T from the two actual stacked equations.
- `ActualPathBlocks.actual_projected_paired`: Laurent projection is the canonical paired path map.
- `ResidualFactorization.residual_zero_of_projection_and_diagonal`: combine the preceding results and the shared diagonal test on the exact paired kernel; conclude M = 0. No free normal entries, no new rank hypotheses.

The detector hypothesis is to be discharged by the existing joint chart theorem for its shared node injection, not assumed in the unconditional H2 endpoint. Strict audit registration added. This new declaration is source-only until actual CI kernel and axiom audit succeeds. No official submission or acceptance claimed.

## Joint chart integration

- `diagonal_reindex`: the actual shared diagonal is invariant under the chosen left label bijection (not a new independent detector).
- `exists_residual_elimination_chart`: specializes `JointEvaluationChart.exists_joint_chart` to the residual elimination theorem, eliminating its detector and kernel-basis assumptions by the existing joint chart construction. Original 206ad431 §§3.1–3.2. The remaining hypotheses are the original path/dimension bounds and label equivalence; the finite-deformation and actual conormal reduction are not yet connected here.

Source only until CI succeeds. This is not the unconditional RECT-H2 target.
