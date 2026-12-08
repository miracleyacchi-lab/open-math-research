# Verification and review record

2026-12-08 JST. Status: written characteristic-zero mathematics with exact
computational controls and independent reviews. The whole assigned parent
remains open. The new geometry has not been compiled in Lean or submitted
to an official checker.

## Sources and start state

The main ledger, RESEARCH_WORKFLOW.md and VERIFICATION.md were read at the
start state recorded in START.json. The previous complete bundle was
verified before new work and remained frozen. The relevant Friedland ledger
was re-read at commit 9bcd36a57354e8c79f95c84d9ae0f2fb3d669904; its blob
2c17b2786fed67b78c88a5b8258814d5b31e27db was unchanged at that point.
The publication procedure re-reads the latest branch and ledger again and
preserves unrelated concurrent work.

Current public research was checked against the exact assigned bounded-factor
statement. Three accepted source files were saved in full and their Git blob
hashes recalculated. The root independently re-read the accepted simultaneous
surjectivity proof, the paired-lift hypotheses, the exact assigned public
statement, and six current PR statuses. This is a targeted comparison, not
a claim to have independently reproved all historical literature.

## New proof locks and independent reviews

| Target | SHA-256 | Independent review |
|---|---|---|
| geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md | 349774b13813980149ed276519bf1f03bdb2f5e625d968ba4baea775b562efd8 | external/SQRT_GEOMETRY_REVIEW.md |
| root/SQRT_TAIL_AND_BORDER_BANDS.md | 52f0cee8e81bf45f893e372c8bc79182d56267eee055ec21c27fefb0e448aca2 | external/SQRT_TAIL_REVIEW.md |
| mixed/UNIVERSAL_PAIR_TRANSFER.md | 0b11b093fa390e4e8095707b61fa7a4cf6020a4695a8b5dadaa7ac8cd91cc5bb | geometry/MIXED_TRANSFER_REVIEW.md |
| geometry/NU3_TRANSFER_LIMITS.md | 7770b597808381e515b479e42016bddfb2421d4227f4d7278b9daaa2a677c0be | root's direct mathematical audit recorded below |

Root separately checked the Ferrers orientation and slot inequalities,
the coefficient-gap support argument, growing first-level bounds and
transport to the same actual tuple. Root also checked the polynomial-kernel
criterion, fixed-size raw matrix and changing quotient, active coordinate
conditions, the old-lift nullity bound, and the zero-tail padding failure.

For the nu3 limitation, N=a-5 and d=gamma-1 give
2d-N=2(gamma-rho), hence at least 4(gamma-rho) total E-strip kernel
dimensions in the old lift when gamma>rho. For naive padding the new
residual E rows vanish on the entire embedded old conormal; their formal
row count cannot increase detection rank there. Both conclusions concern
those constructions only.

## Executed exact controls

Root executed all three current scripts after their final proof revisions:

1. geometry/check_sqrt_surplus.py:
   199978 cap/inequality cases, 15869 new-range surplus cases,
   224708 Ferrers assignments. All pass.
2. root/check_sqrt_tail.py:
   238 dimensions, 23062 admissible cap levels, 137658 critical samples,
   114834 opposite-parity border samples, 183560 contiguous-band endpoint
   samples. All exact integer/rational checks pass.
3. mixed/verify_universal_pair.py:
   32 controls over primes 101 and 1009, including the inactive-group
   counterexample. All pass. The independent geometry reviewer additionally
   replayed the prime1009 controls without editing the source.

The results and complete stdout logs are included. These tests establish
the reported finite algebraic checks. The infinite theorems rest on their
displayed proofs, not on finite extrapolation.

## Correction retained in the record

The first mixed draft stated its coordinate corollary too broadly as
injecting all special kernels. Independent review found that d_G=0
groups are unconstrained by universal testing. The final statement injects
only the active sum over d_G>0, unless inactive special kernels are known
to vanish separately.

An actual m=4 shared-coordinate example has generic local dimensions(2,0)
but special dimensions(6,6). The active pair is universally detected,
while the full special source12 cannot inject into target6. This is now
an explicit negative control at both primes. REVISION_AUDIT.json records
the superseded and corrected hashes. The correction does not affect the
coefficient-map theorem or the raw-matrix openness theorem.

## Packaging verification

verify_bundle.py verifies all file hashes, exact source copies, exact
verbatim proof components, review target hashes, the revised mixed audit,
and the frozen baseline's own independent manifest and reviews. It does
not certify mathematical truth. The ZIP is an exact copy of this saved
text bundle; a clean extraction is checked before delivery.

The source manifest distinguishes accepted external Lean sources from the
new written proofs. Existing public status such as a merged PR or a skipped
check is reported as observed, not promoted into a proof of another target.
No new active Lean module, official submission, external comment, or
automation change is part of this continuation.

