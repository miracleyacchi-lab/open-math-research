# Square H2 — marked contraction rank charts (2026-12-10 JST)

Manual continuation of the exact square H2, not RECT-H2/H3. Target:
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2`.

Added `ResearchVerification/Friedland/TripleMarkedRankCharts.lean` with atomic root registration. It uses the actual normalized own conormal, not independent matrix variables in place of the tensor. If the contraction at a marked direction k is nonzero, its complementary (m-1)×(m-1) matrix has a projective row-rank chart. The chart variables recover the genuine tensor after scaling, with two extra strings of length m-1 for the lost row and column. The exact parameter count is h(2(m-1)-h)-1+2(m-1). The rank-zero stratum and unmarked-direction incidence and the stronger two-/three-equation radial exclusion still require integration. This source is a candidate, not kernel-verified as of publication; local Lean/lake absent. Full strict CI gates unchanged.

Sources: `Friedland/Research/2026-12-09/odd-axis-complete-rank-strata/PROOF.md` §5; `TripleOwnConormal.lean`, `RowRankCharts.lean`, `AmbientMinrank.lean`. Prepublication parent d42559f32591d91a4ac2bdc6ca3fe4dbbb540198. Existing PR #227367 is open; H1 already submitted, its local verification reported in PR body; H2 split only, no official H2 proof or new PR. No duplicate submission, no modification of rectangle research. Changed-blob storage budget reviewed in lieu of unavailable full local preflight; exact main ref update with expected parent and no force.
