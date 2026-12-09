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
