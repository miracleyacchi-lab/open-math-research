# H2 formal integration staging

The official target remains H2 of the merged 169348 reduction. The old
227367 batch remains untouched. This is not an official proof submission.
The new GroupedCollisionGlue module proves the exact linear algebra
interface (conditional on actual simultaneous local detector injectivity),
the coordinate tangent matrix correspondence, and a general modular
right-inverse lift. It is not a proof of the algebraic-geometric detector
rank/minrank hypotheses or the full H2.

The current container has no lean/lake/elan and DNS access to github.com is
unavailable. The research root import and new module are published
atomically for the pinned strict research CI. No local compilation or
official checker acceptance is claimed. The original finite certificate
records and all existing official PR files remain unchanged.

Source: grouped-collision-unbounded-odd-closure at d8c4e862f65e1297946f8616717d3d851f018807
and odd-axis-complete-rank-strata at 869779d44091a63d67ea8da2a57e18ba12c4fde9.
The generic modular right-inverse lift follows the checked
SixSliceCertificate.complex_surjectivity proof from the merged
R1.H2.R2 ancestor, with the prime parameter generalized.
The existing public CriticalReduction.bounded_of_witness (merged R1)
already supplies the exact integer-grid bridge for official submission.

## Strict CI and submission gate (2026-12-09)

- Initial publication: 3ea93080bee2370a302cc6e2d8280ca7b3161116.
  Run 48265158755 failed on GroupedCollisionGlue: reserved identifier
  `prefix`, unused section instance, unused simp argument and sequence-focus lint.
- Corrective commit: 86dac457175f2b3a0c96fc19ec24e649edbf4bfd.
  Run 48265878755: pinned versions and active module coverage passed;
  build/kernel/axiom audit was still in progress at this status snapshot.
- Remaining gates: formalize the geometric hypotheses (including the
  two-plane and three-plane incidence bounds, repeated-direction local
  dimensions, simultaneous polynomial nonvanishing, and width growth),
  lift and check finite rank certificates in Lean, formalize arithmetic
  allocation and exhaustive width coverage, independently integrate even
  and small-odd cases, then check exact official H2 without assumed
  detectors or unproved geometric statements.
- No new official PR was opened. PR #227367 covers H1 and the proposed
  H2 split only. Do not duplicate that split or separately submit child
  proofs before the reduction is merged. The paper candidate is not a
  complete Lean proof. Recheck current official eligibility before submission.

## Verified gluing and three-slice integration (2026-12-09)

- The corrected GroupedCollisionGlue at 86dac457175f2b3a0c96fc19ec24e649edbf4bfd passed the full strict research CI, including kernel recheck and axiom audit, run 48265878755.
- ThreeSliceAllWidths.lean provides a direct all-width a=3 proof candidate using explicit bounded factors and a homogeneous two-cell elimination. Its first run 48272288499 failed at simp normalization of multiplication by zero, one nested finite sum, and a bound proof. Commit 279344dc4a1d3d3999258f7adabb4f8a89c7b303 corrected these. Run 48273025570 had no reported proof elaboration errors in this module, but failed --wfail due to two unnecessary sequence-focus warnings at lines 262 and 266; it did not complete kernel/axiom checks. The next source revision removes these two warnings and adds direct axiom reporting for official_three.
- The theorem official_three has the exact ceiling count, finite integer coordinate bounds, quantifier order and odd-square exclusion of the a=3 component of the registered H2. It is not the entire H2, and is not a proof of an independently registered child. Do not claim verified before the corrected CI completes.
- Latest official main observed a328991182052b72a73fa54a7cef2a8661725330. Existing PR #227367 remains open/unmerged at ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f. No official mutation or new PR. Continue formalizing the pair/triple local geometric rank theorems, width growth and exact anchor certificates; the newer even-grouped-closure paper reduces shared dependencies.

## Exact width arithmetic and upstream reuse (2026-12-09)

- ThreeSliceAllWidths at fc72276e5a03d70645288b4278bb1d5f98cb76b6: strict CI 48273710216 completed successfully.
- The upstream merged reduction R1.H2.R1.H2.R3 also proves the a=3 case (ThreeEvenWitness.spans_three_even, ceil_three_even), and upstream merged PR219231 proves the four-slice case. Its public FourSlice.spans_of_blocks and ceiling plus CriticalReduction.bounded_of_witness give the exact H2 bounded witness for every m>=4. Reuse with attribution; no need to resubmit these as new claims.
- Added ResearchVerification/Friedland/SquareWidthAnchors.lean, active root import in 0628acf171c355d390bf88d94dfad1df236396f1. Run 48277821088 failed on four multiplication-order elaboration errors (ceilDiv_le_iff_le_mul uses denominator first). This revision corrects all four and adds the expected-rank border budget. Do not claim kernel acceptance until this revision passes. The literal H2 integration still assumes the seed witnesses and geometric width-two growth for every other allowed first axis; the anchor bound does not make the unbounded first-axis range finite.
- Official PR227367 remains open/unmerged at ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f; PR169348 merged. No duplicate or incomplete official proof submitted.


## Width-two integration handoff (2026-12-09)

- Strict CI 48278308411 success for SquareWidthAnchors at f95c38736db5b71df7cd9026ca3cd3df830407f0. Existing a=3,4 upstream proofs reusable.
- New research modules: CommonBorderGlue (7d50da0), BorderNormalForm (aea8b54), ReservedBorder (688ed1c), TensorBorderGlue (d58e52e), FiveSliceBorderGadget (1b3446e), EvenBorderConormal (f1bc28f), TensorBorderDuality (3e3adbf), EvenBorderWitness (9e42460). Corrections 72b7270,3febeee,c66c059. Earlier logs confirm CommonBorderGlue, BorderNormalForm, ReservedBorder elaboration and allowed axioms; no full root/kernel success yet. Re-read CI48288923277/current head and repair every error and warning before claiming verification. Five-slice actual scaled 16×15 matrix checked exact mod101 left inverse; scaled minor det67. No fake success or unproved assumptions.
- Next: check EvenBorderWitness, finite cardinal equivalence using Fintype.card_subtype_compl and Fintype.card_subtype_eq, pad arbitrary old count, original Spans-to-base polynomial witness, reindex axes and point counts, connect to SquareWidthAnchors. Then odd border, two/three-plane incidence and rank strata, finite certificates and all allocation/coverage/small odd integration; audit paper dependencies. Complete exact official H2 and checker before official PR. Preserve existing PR227367 and avoid duplicates. Hourly task updated to prioritize submission until complete; no continuous unattended execution beyond scheduled task.


## Manual Lean integration — 2026-12-09

User requires manual Lean formalization and official submission, not delegation to scheduled research. This session directly inspected exact GitHub sources and CI logs, wrote the following compact active Lean modules and updated the root atomically. No new automation or official PR was created.

- Reused upstream CriticalReduction.Grid and bounded_of_witness with attribution in BoundedGrid.lean (985a73692ab19f1cd0d1135e75fce2432c4a567f; exact upstream blob 34ef7941b6dc9418c877acd25fef135c4b446715).
- GenericSquareGrowth.lean (05ce6fd55bfe559df8a2d4a762d846240ebd5d3a) gives exact tensor reindex, base polynomial witness, actual three-arm border growth, bounded-grid conversion. EvenSquareGrowth.lean (0032c8daf9ca9e1925aa7de03bd84cdc704957fd) adds old-point padding, cardinal equivalences, exact expected-rank budget and fixed-even-axis anchor induction; its complete build remains to be checked.
- Corrected FiveSliceBorderGadget cast, TensorBorderDuality summation timeout, EvenBorderConormal lint and type universes (9cccf56,6a130db). Run 48291166195 reached elaboration and permitted axiom print for the gadget and even border interfaces; failed due to remaining strict lint in GenericSquareGrowth and EvenBorderWitness. Lint fixes d6fa667ae74f1587ff29714911f22d57710d95b5; run 48292257491 pending at snapshot. No claim of full root/kernel CI success for these revisions.
- OddBorderPolynomial.lean (6481b053b5432c662f5b7b5b9ad77bcf31f48cd2) implements actual divided-difference polynomial, root count, elimination of high reserved coordinates, coupled relation and residual reserve elimination. OddBorderFreeCoordinates.lean (6ce4881fdbe528675e359714f2aa91683cea79a6) implements cyclic pair isolation and four positive moment equations. Both new modules await strict CI. Run 48291611794 in progress at snapshot; run 48292150989 canceled by later source push. No auto task was used for these proof edits.
- Remaining: correct latest CI, connect literal odd radial equations to polynomial, group packing for 3/4/5 and mixed parity, assemble arbitrary odd border. Then formalize geometric pair/triple incidence, structured minrank, actual finite certificates and allocation coverage; small odd proofs; exact H2 official checker. No official H2 submission; existing PR227367 open/unmerged unchanged. Prior full paper candidate needs dependency audit. No local Lean/lake; CI is an executable verification mechanism, not scheduled research. API changed-blob scope/atomic root check, not a local full-repo storage preflight.


## Continued manual odd-border integration — 2026-12-09

No scheduled research delegation. Read exact proof at Friedland/Research/2026-12-07/assigned-square-parent-universal-border/PROOF.md section 2.3 and the latest Lean CI logs. Directly edited and published compact active Lean modules with atomic root imports and expected-head updates, without touching the official PR. Current code head 90456f2ecc881f3493ed7dbf945c248afcc34d89, runs [{"id":48295494734,"status":"in_progress","conclusion":null}] at observation.

- Run 48292257491 compiled even_width_step and even_all_widths_of_anchors, cyclic pair elimination and four positive moments, FiveSliceBorderGadget.injective, and exact generic/actual border glue; printed only propext, Classical.choice, Quot.sound for these declarations. Root CI failed on OddBorderPolynomial, so no full-root kernel replay claim.
- Corrected OddBorderPolynomial in e5e5e53a6602ae8b0cc6fdfd039f3b7fa81e4417. Run 48293765196 compiled all three endpoint declarations (root count, coupled relation, reserved zero) with permitted axioms, as well as OddBorderRadial.radial_identity and radial_polynomial_zero and OddBorderConormal.odd_conormal. The latter two modules had strict warnings; corrected 48d17731f4542ff3a4e96bee39dd81a5d5ec1d11. OddBorderWitness.odd_border also compiled with allowed axioms in run 48294447658; ordinary_pairs_zero elaborated and showed allowed axioms in that run. These are local declaration compilation/axiom evidence, not full-root CI or H2 acceptance.
- Actual radial evaluation identity factors the extra-point equation into (x-t)^2 times the divided-difference polynomial. Coupled coordinate relation p=t^3 q and exact free-detector hypothesis retained. OddBorderConormal and OddBorderWitness give the exact original border witness from that detector, with old factors supported only on their genuine coordinates. No invented local rank hypotheses.
- New sources: OddBorderRadial (66bf1df), OddBorderFive (997f509), OddBorderConormal (b9917dd), OddBorderPairAssembly (7906db1), OddBorderCoupledAssembly (1b2898b), OddBorderWitness (0a823be), OddSquareGrowth (f391af8), OddEvenOrdinaryGrowth (08a4a08), OddBorderMixedAssembly (a2bc8f0), OddBorderSmallMixed (90456f2). Fixed old matrix row/column order and explicit sum point types in 48d1773 and ecf3789. The new five-slice actual row equation bridge, grouped star and mixed assemblies, full odd budget/reindex and width-step code require latest strict CI and fixes. Do not claim these passed before checking the actual revision. Some queued earlier runs canceled on newer pushes, not proof failures.
- Remaining proof work: complete odd ordinary-coordinate count odd case by 4-block plus 3/5 terminal block with exact total rank budget; check all modules with strict root kernel/axiom CI; then pair/triple geometric incidence, minimum rank, finite certificates, integer allocation, low odd anchors and complete H2. The original H2 is NOT closed. Official PR227367 open/unmerged at ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f. No new official submission or mutation. No local Lean executable, repository-wide storage guard not run locally; compact changed-blob/atomic root checks instead. Preserve previous records.


## Manual universal width integration and pair incidence foundation — 2026-12-09

User expressly requested manual Lean implementation and submission without scheduled research delegation. Directly read official H2 (unchanged upstream blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc), paper sections 2–6 and CI logs; authored compact active Lean source and corrected observed failures. Current code e647d6df96dc31b9a9b858ed09a89606b9d33781, CI [{"id":48305335080,"status":"pending","conclusion":null}] at snapshot.

- 48301077631: exact five_mixed_zero, odd_budget, even_ordinary_budget, odd_width_step_of_detector, grouped_star_zero, mixed_assemble and four_detector compiled and printed only allowed axioms; root failed on strict unused section variables, a positivity proof and casts in OddEvenOrdinaryGrowth. 48301419220 independently compiled OddMixedBlocks.sum_detector and product_detector with permitted axioms. Corrected in 7d1b923e265e9f2fd17fd57976fdc9cd9b062699 and follow-ups.
- 48303399795: compiled the three-/four-/five-slice detectors, mixed assembly, exact odd width step with even ordinary count (OddEvenOrdinaryGrowth.width_step), and PairOwnConormal.pack_injective, pack_surjective, finrank_eq. The latter proves precisely 2u^2+2ku+S for the normalized own-mark conormal with S counting ordered distinct equal-slope marks. All these displayed only propext, Classical.choice, Quot.sound. PairOwnConormal warnings repaired in f205300b7e3acbbecb65353cc6efbf00daf86718. OddMixedGrowth had only a final five-block slope transport error at that revision; replaced implicit simp by explicit function equality in f205300. The full odd mixed step and UniversalSquareGrowth have NOT yet been confirmed compiled at the latest revision. UniversalSquareGrowth would discharge every allowed width-growth implication, leaving exact anchors at unbounded first-axis dimensions; this does not prove all anchors.
- 48304025450: RationalIncidence.localization_trdeg, chart_relation, exists_avoiding_charts all compiled with permitted axioms. A principal localization retains the parameter count and allows honest specialization at nonzero denominators; a finite family of rational charts of strictly fewer parameters is excluded by a nonzero polynomial. Individual geometric rank-stratum rational parametrizations are still required. This is not yet a proof of the paper's pair/triple incidence bounds.
- New candidates ScalarSupportDetector (3fc005e, repaired e647d6d), PairRankOneExclusion (07fe735), PairSupportCardinality (526ebee), PairOwnActual (5d3a91a) supply actual common radial evaluation on finite support carriers, rank-one support restriction, exact carrier count (u+G)^2-G, and normalized conormal/actual tangent equivalence. Latest strict CI must validate these; no unverified module called proved. Prior ScalarSupportDetector error was a Fin coercion and omit placement, corrected. Root checks retained, some earlier runs canceled by new pushes. No local Lean/lake; no full-root kernel success claim for this batch.
- Remaining: inspect latest root CI and finish universal width interface, then actual rational charts for pair/triple rank strata, group detector rank and minrank gates, finite GF certificates and all-dimension allocation/anchor closure including small odd cases. H2 whole remains unproved in Lean. Official PR #227367 state=open, merged=false, head=ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f; no official PR mutation or new submission. No scheduled research task was started or delegated. Source and matching root imports saved atomically, no force update or checker weakening; compact changed-blob review rather than unavailable local storage guard. Retain all previous records.


## Manual universal width verification and scalar rank-chart integration — 2026-12-09

No scheduled research delegation. Run 48305335080 at e647d6df96dc31b9a9b858ed09a89606b9d33781 reached compiled declarations UniversalSquareGrowth.odd_width_step, width_step, literal_h2_of_anchors and OddMixedGrowth.odd_ordinary_step with permitted axioms (propext, Classical.choice, Quot.sound); ScalarSupportDetector.local_specialization/simultaneous also compiled. The root run failed on PairRankOneExclusion.exists_no_rank_one due to distinct Fintype instances for the same subtype, and PairOwnActual.ownY required noncomputable. Fixed those in 63f7928e6df023c6c59d30699ada5b8f3cf3f7cd (48307914105 in progress at snapshot). This is declaration compilation/axiom evidence, NOT a full-root kernel success. Width-growth obligation for all allowed axes is now mathematically/Lean-elaboration closed, but unbounded-first-axis anchor theorem remains.

Manual new active Lean candidates: PairIncidenceArithmetic.lean (79b1091b11b01c583a252594070cffdd0c031c5a) gives integer pencil codimension >=g(g+1), structured Schur bound 4D<=4h(k+2u)-3h^2 and exact ceiling, plus exceptional carrier arithmetic. Independent local Python integer regression: 87,290 pencil cases and 278,460 Schur cases, no errors. ScalarRadialIncidence.lean (7261cce83a26a53739734b8cc62c6b14a0262c92) uses actual one-coordinate pivot charts for the scalar bilinear equation, with common product denominator; when y contraction is zero it uses a genuine nonzero matrix-entry y pivot, otherwise a z pivot. RowRankCharts.lean (2d7ad4910efb3e3c4309721afd043a7d8ab8e2e0) constructs projective polynomial charts from actual selected row bases with identity pivot rows and one normalized nonzero basis entry. AmbientMinrank.lean and radial_relation (ee22a0fd4491dad49f897e585f29e024417179f1) connect the exact h(m+n-h)-1 variables to exclusion of all nonzero matrices of rank <=H by >=H(m+n-H) radial pairs. A concurrent research commit changed main; the new code was integrated on the updated head with expected-SHA nonforce update, not overwritten. Independent GF101 algebra regression: 5,700 identity-row normalization cases, 5,700 y-pivot and 5,700 z-pivot cases all passed; this checks identities only, not Lean or genericity. No generated dense data committed. New modules are candidates awaiting strict CI, not yet kernel-certified. Current code head 5670bcea81e7cd3473d744e1be168f4a08c48b34, new code CI [{"id":48309958185,"status":"pending","conclusion":null}].

Official H2 exact statement previously checked. PR227367 state=open, merged=false, head=ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f. The merged four-slice upstream proof PR219231 can be reused, not re-claimed. No new official write or H2 submission. Outstanding: strict CI for all new modules; actual structured Schur rank chart cover and pair pencil/rank-two radial dimension, triple overmarked/satellite certificates and incidence, schedule arithmetic and all anchor closure including small axes, exact official proof and checker. No local Lean/lake. GitHub returned transient 429 during the turn, recovered; all reported code commits confirmed on main. No research automation used for these edits.
