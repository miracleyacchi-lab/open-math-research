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
