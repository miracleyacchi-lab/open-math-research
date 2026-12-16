# Formalization of the unified RECT-H3 manuscript: phase 2 (2026-12-16 JST)

Mathematical source: the complete strict and inclusive proof at [406860f](https://github.com/miracleyacchi-lab/open-math-research/tree/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3), with the unified article at main, LaTeX blob fff37143875ccb41702589909606413e1773312f. No claim of independent audit of every geometric appendix.

Verified base: [05f531ff](https://github.com/miracleyacchi-lab/open-math-research/commit/05f531ff480a99b095e3853996b338865007534d), [workflow 49607031045](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49607031045), success in compile / independent kernel / axiom audit for all five baseline modules; all baseline Lean files unchanged. Prior paper proof remains in main; this additive branch does not merge or rewrite its research ledger.

New candidate modules:
- PlateauProjection: exact ceiling-budget and integer interval equivalences; general same-number-of-labels projection in third dimension; same-critical-rank bounded grid consequence.
- PaperAssembly: explicit predicates for manuscript branches and exact integer exhaustion; all geometric hypotheses remain named fields of PaperInputs, with no claimed instance. The final strict and inclusive theorems are conditional on these inputs, not on hidden assumptions.

Verification: build / independently check / audit just the two new modules. Existing source SHA-256 manifest is checked before use. The manual verification script can still request all seven explicitly or by default. New module results remain pending until the run succeeds.

Next: upper equality; radial quotient and genuine rank/dual bridges; discharge actual geometric gates following pinned dependency DAG rather than replaying arbitrary parameters. Finite gate and finite field proofs need independently sound checkers with bounded resource usage.
