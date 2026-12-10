# Manual square H2 formalization status, 2026-12-10

Exact target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2; official statement blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc. H1 PR227367 open/unmerged, no new official write. This workstream does not cover rectangle H2/H3.

## Verified new declarations
* Symbolic round 2 (48446139619), job 148810148696: AffinePivotChart (4.2s), pivot_system, numerator_recovers, recover_of_rank, allowed three axioms.
* Same run job 148810148556: NormalizedAmbientMinrank (3.1s), normalized_open and bilinear_transport, allowed three axioms. Downstream failed on older two-radial source. The normalized total-pair scalar gate is individually checked. The earlier MultiRadialIncidence and TripleMinrankOpen checks remain valid.
* The same run job 148810148013: TripleLowRankCover reached only an unused simp warning after the dependent marked index repair. This is NOT a strict success. 0a79f4981b7b965e1a047fa9e0aeac76a9798f7c removes the observed unused simp argument, fixes multiplication order in the cardinal inequality and makes the two-equation dimension argument explicit to resolve the actual parser/Matroid type errors. Recheck the repaired modules before claiming them verified.
* PackedProduct diagnostic 148808779850 failed at no_carry because nsmul simplification left a natural cast. 0a0e137d7b77407734029238b88aeddac19d9e62 rewrites by an explicit sum_const equality and keeps all certificate conditions. No successful packed pilot claimed.

## Literal certificate coverage
Confirmed 12 of 40 jet templates: 0,1,2,3,9,10,11,18,19,20,27,28. 29 split into 4 row blocks and 4 packed candidate await strict checks. b6aaa4998ae0078772a0c8e25531d1a3141045c2 ports 5,12,13 (105,108,126 rows) using the same individually validated PLU technique, in 3 independent row blocks per template. Exact external arithmetic replay in one-satellite-plu/check.json: 38565 product entries, 1017 integer dependencies, 77130 packed digit round trips, 339 nonzero diagonal entries. All original factor arrays and selected columns retained, unique source ~140KB for three templates. 17/40 active by the current checking approaches; 12 verified, five unverified, 23 not yet ported. The original archived proofs and sources remain. Ordinary 22 cross templates in the earlier 48445327535 finite job groups still running/queued at last read; no newly verified cross count claimed.

## Remaining completion obligations
1. Finish strict checks for existing low-rank gates, pair-local exact corank and the packed checker; no new alternative strategy required just for additional uncompiled lemmas.
2. Finish literal jet/cross certificate checks and the full satellite overmark theorem, including prefix lift and common-factor gluing.
3. Formalize the sharp pair/triple grouped detector and structured pair rank strata of the existing paper proof; the sufficient pair-local alternative does not discharge all small-axis schedules.
4. Integrate the precise arithmetic schedule and all remaining even/odd anchors with the already checked universal width-growth implication.
5. Verify exact original H2 end to end with strict build, leanchecker and axiom audit; then official checker and submission. No claim that only simple syntax fixes or waiting remain.

H1 remains submitted, not accepted; H2 not submitted. No scheduled research delegation. Local Lean/lake unavailable; individual CI checks used. Main update nonforce expected-head, concurrent research preserved. All changed ordinary blobs checked against existing budget, no full local repository guard possible. Parent 0a79f4981b7b965e1a047fa9e0aeac76a9798f7c.
