# RECT-H2 — faithful residual factorization diagnostic repair

Source: 206ad431a75f4703acdeecdc1884b18822918bd3, castling-exact-repair-and-unequal-floors/PROOF.md §3.1–3.2; canonical 2c864453cf1c21eb6a62743121b5834ac26ce89e §5–6. Official definition blob e14cfa345c4ce68b585750a8d302e50e45d18b4e read back. No mathematical statement changed.

The actual inverse I₀ recovers the selected coordinates of each column: I₀(A₀ v)=(I₀ A₀)v=v. Rewrite this inner identity explicitly, rather than allowing the first rewrite to select the outer A₀(I₀ ...). The two-sided matrix factorization, stacked-kernel reduction and literal diagonal chart statements remain unchanged. Omit exactly the unused instance arguments identified by the linter; no warning suppression.

| Source step | Existing declaration | Status |
|---|---|---|
| Recover a column from left inverse | reconstruct_columns | repaired, pending strict check |
| Actual left/right factors | factor_two_sided, factor_of_stacked, actual_factorization | pending strict check |
| Laurent projection and shared diagonal | residual_zero_of_projection_and_diagonal, diagonal_reindex | pending strict check |
| One tuple before all residual slices | exists_residual_elimination_chart | pending strict check |

Dependency: JointEvaluationChart → ResidualFactorization → actual finite deformation (§3.1, canonical §5) → partial tangent gates → PaperAssembly → exact official grid target. The last connections are not certified by this repair. No alternative proof or coefficient search.
