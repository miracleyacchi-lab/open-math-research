# RECT-H2 residual factorization section-scope repair

Original 206ad431a75f4703acdeecdc1884b18822918bd3 §3.1–3.2 and canonical 2c864453cf1c21eb6a62743121b5834ac26ce89e §§5–6. No mathematical construction or statement replaced. Previous inner matrix-product rewrite now elaborates. The prior run identifies remaining parser errors: declaration doc comments precede omit commands, which is invalid. Put omit outside the documented declaration instead. Explicitly omit unused Fintype R in reconstruct_columns. No lint suppression.

| Declaration | Change |
|---|---|
| reconstruct_columns | omit unused Fintype R |
| actual_factorization | move omit before doc comment |
| diagonal_reindex | move omit before doc comment |
| factor_two_sided, factor_of_stacked, residual_zero_of_projection_and_diagonal, exists_residual_elimination_chart | unchanged |

Dependency: JointEvaluationChart → ResidualFactorization → actual conormal finite lift (ActualNormalProjection, FiniteDeformation, original §3.1) → local partial tangent gates → SupportedGluing → PaperAssembly → ExactTarget. Generic repair/structured Fourier/castling and all five unconditional geometric gates remain incomplete. Next: assemble the genuine conic base and the auxiliary cross equation into the already formalized finite_lift; do not treat the residual chart as a proof of full tangent span.
