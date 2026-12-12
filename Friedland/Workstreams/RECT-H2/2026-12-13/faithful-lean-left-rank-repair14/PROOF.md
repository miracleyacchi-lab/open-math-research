# RECT-H2: LeftRankOpen diagnostic repair 14

Original 206ad431 §§3.1–3.2 and canonical paper §5, original alpha-weight polynomial rank open. No change of theorem statements or constructions. Current official definition blob e14cfa345c4ce68b585750a8d302e50e45d18b4e.

| Source declaration | Change |
|---|---|
| eval_leftEvalPoly | Omit the two unused section instances, per actual warning. |
| eval_leftStackPoly | Convert RingHom.mapMatrix to Matrix.map for adjugate; explicitly type P and D as Matrix and instantiate Matrix.map_mul on these two matrices, to avoid CStarMatrix inference in the original error. |
| exists_left_rank_open | Use rank_le_card_height for arbitrary finite index types instead of Fin-only rank_le_height. |

All three are elaboration/linter repairs, not a new proof. See [actual failed run](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49010199496), job 150747247484. The log has the warning at line 28, rewrite errors at 76 and 91, rank bound type mismatch at 151; no OOM or timeout in these diagnostics. Lean emitted sorryAx for the failed elaborations; none is accepted as verified. Source at 917c6e72563e6b275eed63ed08bdabba93377ef6 still has the exact failing blob efbba7983ab429c61424324bd655697d482c24c7. No retry of old job.

Dependency DAG: WeightedMoments / EvaluationChart -> LeftKernel / LeftStackedRank; SharedWeightOpen / GenericRankOpen -> LeftRankOpen -> actual joint prescription and eventual PaperAssembly gates. Canonical paper §§2(a), 2(b), 2.1, 3, 4, 5, 6 still require the existing unclosed connections. No independent complete audit of the historical dependency chain.
