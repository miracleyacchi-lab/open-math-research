# Manual square H2 continuation (2026-12-10 JST)

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2. No RECT-H2/RECT-H3 or Erdos edits.

## Observed exact verification

* Previous diagnostic 48418540744 built CompactModularElimination, SquareGroupedArithmetic and TripleOwnConormal with --wfail; printed permitted axioms. The independent follow-up 48428708644 arithmetic job 148749166879 completed successfully for both arithmetic modules. Its charts job built TripleOwnConormal and TripleSecantPolynomialChart with permitted axioms before the direction chart and marked scoped-command errors. The finite-pilot job built SatelliteJetTemplates (including corrected prefix_independent), then received runner shutdown, not a diagnosed mathematical error. The full root/kernel/axiom audit has not succeeded.
* Actual diagnostics 148749167110 and 148749166789 identify sparse finite subtype sum instance mismatch, direction-vector/decidability simplification failures, KernelPivotChart type ascriptions and statement-time Decidable, and a scoped-Classical doc comment syntax error. Source fixes e783b4b5154cd7d57d524266e8294061ae17070c and 43ea2cc39e07abb131f83933c47d977f2a03a6e9. They are candidates, not confirmed compiled.
* 734a5cb234e36068ff26fc942bb80737105bb651 separated the diagnostic into arithmetic/charts/incidence/finite-pilot jobs with fail-fast false, same strict --wfail and no cache writes. The heavy pilot cannot prevent other jobs from returning diagnostics. No changes to strict workflow, pinned version, root kernel replay or allowed axioms.

## Actual Lean additions

* da661349f123c6d0728b1e6184052cf452a2fb93: RankPivotSelection, full rank row selection, surjective row restriction and actual nonzero square minor of any size <=rank; connect to KernelPivotChart.
* f9f149399efd10b170b26c218a98995e9b139f63: MultiRadialSelection, genuine omitted-row coefficients, nonzero combination minrank, simultaneous two pivot choices and exact parameter budget. Complete finite chart cover and multi-pair incidence theorem still outstanding.
* 50ef9832381a6db37e87ed51167e93f81b1ddb11: TriangularProductCertificate, compact rowwise PLU pilot and checked_of_unit interface. External exact replay 5625 product entries, 225 integer dependence entries, 11250 digit round trips, 75 nonzero pivots and 75 distinct permutation rows; same original integer factors and selected columns. Unique packed Lean certificate data (pilot only); generator and scope in ../pilot-plu/PROOF.md. No raw dense matrices saved. Every certificate condition must still be kernel checked.
* This commit adds a calc avoiding dependent rewriting in the rank lift and triggers diagnostics on the latest pilot, with the independent triangular certificate module tested before its data. Prior run 48429600265 predates the pilot and syntax follow-up. Latest strict run at observation 48430251931 pending.

No local Lean/lake/gh executable (checked in container), no full local storage guard; regular changed blob size budget and atomic root registration checked via API, no force update. No new official PR or claim of full H2. H1 PR227367 open/unmerged with 98 files at unchanged head ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f; no official acceptance. Remaining: strict verification, complete multi-equation charts, grouped and pair/triple bounds, all finite certificates and anchor integration, then exact official H2 proof and checker. Parent 50ef9832381a6db37e87ed51167e93f81b1ddb11.
