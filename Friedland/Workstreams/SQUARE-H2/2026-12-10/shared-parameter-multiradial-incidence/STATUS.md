# Square H2 — shared-parameter multi-equation radial incidence

Exact square target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2.

## New formalization candidates

* 70abe25f8b6623012c30018be6f5a46663fdd8fb fixed actual secant geometry/explicit matrix/certificate errors from diagnostic 48430432401.
* e15ca006c611cf8bd7c90665762ec19c0c500084: KernelPivotChart.numerator_recovers retains the common determinant.
* 0efe32822876dabd88fcb2ec4806862175063717 and 3f7a507d137c021acd93f3faa6b203de74a4d50f: actual full and rank-deficient two-pivot polynomial pair chart, finite pattern cover with fixed original P parameters and private count m+n-d.
* 3e83c75eec17634f57ef4725ff2b25bb34848117: MultiRadialIncidence.multi_radial_relation. Under the intrinsic minrank premise and N<dE, the finite cover uses N+E(m+n-d) variables. A common product of actual denominators yields a single exclusion polynomial via RationalIncidence. This is a candidate theorem, not yet Lean verified. Grouped detector/other rank-stratum integration and full H2 remain incomplete.

## Observed checks

Diagnostic 48430432401 successfully built TripleMarkedRankCharts, TripleDirectionCharts and SparseRadialExclusion. Diagnostic 48435360116 built TripleSecantGeometry, TripleUnmarkedCharts, TripleFirstConcise, and TriangularProductCertificate with --wfail and printed allowed axioms. The unmarked rank cover timed out at the default elaboration heartbeat limit; raised only that theorem's finite limit in 16071e223bdbaa5d0b21e27f8700f9fc66858267. Fixed actual RankPivotSelection embedding errors and unused KernelPivotChart simp argument. No root-wide kernel verification claim. Literal Tile3 pilot 148772605477 ran to the specific stage-index and finite integer-dependency decidability errors instead of runner shutdown; 4b8008c152f68395a0dc704f028d47646bd90e9e fixes the errors and adds individual axiom reports for the PLU proofs. Pilot not yet accepted. Retain all original supports, selected minor and integer data. All new proofs require strict CI.

## Reproducible finite algebra controls

The stored replayShared function was executed in the connector runtime. It checks actual omitted-row relations and kernels, determinant clearing in the second pivot, and shared common-denominator recovery for groups of four pairs over GF(101) and GF(1009). Uses truncated shifts with nonzero column scaling and explicit structured/random vectors. No claim of testing arbitrary tensors or replacing kernel proof. Result in check.json.

## Submission

H1 official PR #227367 remains open/unmerged (98 files, unchanged head ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f). No new official write. H2 not complete or submitted. Local Lean/lake absent; checked using pinned diagnostics only. No strict checker weakening. Small handwritten Lean and reproducible source; root imports atomic; changed-blob budget verified via API, whole local storage guard unavailable. No changes to other workstreams. Parent 3e83c75eec17634f57ef4725ff2b25bb34848117.
