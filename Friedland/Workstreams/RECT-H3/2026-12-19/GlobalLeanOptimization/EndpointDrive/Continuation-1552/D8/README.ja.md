# D8 physically selected Gale arms: continuation 15:52

The fixed input is the new coordinate-complement seed1 witness only, anchored by the accepted actual pair and original label maps from h3-publish-1522/D8. The old seed's pair, arm receipts, and H are not reused.

D8ArmH1552 provides one literal packed sharedH on the same 57 marks × 57 rows × 8 columns. This exact definition is used by every local arm and both reduced mixed matrices. The fixed coordinate labels remain the same e8/e2 via D8CoordLabels1522.

The sparse fibers are verified against every support coordinate before use. phys_read1552 imports the exact symbolic support-arm/list equality and reads the short list into the actual two-arm equations. Each actual input provides both entire arms; selecting the nonzero-index 12+37 equations is sufficient for a one-sided containment into the declared H basis. No independence for discarded rows is claimed.

A local arm uses 49×57 physical arm entries. One row block separately verifies the physical sparse coefficient, the right packed word, its integer normalized output, and the pivot/free block formulas. The combined theorem reuses all 49 word receipts, then composes the actual kernel with the typed left-normalization theorem and the common normalized kernel soundness theorem. Packed exact arithmetic is deterministic and no external calculation is trusted. A row block alone is not an arm containment theorem.

Run in the established workspace with the pinned input npz:

    python3 armgen.py 0
    bash run-marks.sh /PATH/TO/WORKSPACE 0

More mark indices can be passed to run-marks.sh. A generated file of a module with an accepted receipt is never replaced. Replay skips frozen acceptance only after source/object/log hash verification. BATCH-SMALL-CHAIN permits two short adjacent module receipts under the existing lock cap (41s, unchanged per-module 22s strict and 17s independent); unset it for one module per guarded invocation. CHECKPOINT-CUTOFF is a local timestamp to stop queue starts. Retain the pinned resource constraints and original proof outcomes.

4b9a56f970f9107ad605e79feab3933048bd2b1b6452368afbda6bc62503d839  ../../h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz

## First measured, sealed arm

Original mark 375 (mark-position 0) was sealed from the actual 49×57 selected physical arm and the same common N. The Lean exit is RectangularH3.D8Arm1552.M0.actual_arm_containment1552, given actual armsZero1422 on that mark at fullN.mulVec z, returning ∃ w, z = hMark.mulVec w, where hMark is exactly sharedH 0. It is one-sided containment and suffices for the final factored consumer. It does not assume a matching physical arm or use the old seed.

49 selected physical rows = 2,793 readbacks and 49 packed normalized rows. Per-mark timing across all 10 accepted modules: strict 27.447s and independent 35.007s, peaks 3,227,132/2,808,788 KiB (excludes common prerequisites, guard waits and failed diagnostic). Final containment itself: strict 3.289s and independent 4.071s, allowed standard three axioms. One initial style-linter rejection in typed assembly was fixed by explicit arithmetic calc, not suppression or a replay of any accepted shards.

The next marks use the same row grouping and original labels 376 (position 1), 377 (position 2). For mark1 only, up to four already-benchmarked short modules can share a 41-second capped lock section; all receipts retain the original independent limits. A follower with an already verified receipt checks the exact hashes and does not take the guard. Reset/discard CHECKPOINT-CUTOFF on a later authorized resume; it is a local run bound, not a mathematical input.


## Checkpoint
- Position 0 / label 375: sealed exact arm containment (all 49 physical rows + arithmetic + typed assembly + final one-sided production).
- Position 1 / label 376: all 49 physical rows (2,793 coefficients), all corresponding packed output equalities, and all pivot/free formulas accepted. No final containment claim: the guard was acquired only after the safe start cutoff, so D8ArmAll11552 and D8ArmDone11552 were not started. Resume by launching D8ArmAll11552 (and D8ArmDone11552 after it if batching is off). This avoids replaying any accepted block.
- Position 2 / label 377: source generator output only; not strict or independently checked.
- No remaining running verification from this work. No official GridSpan, exclusion or submission; full factored Gale goal still requires each remaining arm and both reduced mixed injectivity premises.

