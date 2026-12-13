# Minimal-import arithmetic bundle and verified Boolean geometric bridge

The 495-code Boolean audit passed strict build and kernel at run 49080140063, job 150973056298. Build peak 10,801,568 KiB, kernel peak 8,356,476 KiB. The earlier proof using CompactCarryAudit plus the exact geometric bridge passed at run 49078812005, job 150968909218. Both are checked, but the measured build peaks still exceed the official target.

This experiment preserves every proof body of the accepted Boolean audit, its code table, and the Schur arithmetic source. The only arithmetic change is import selection and concatenation into one module (source blobs pinned below). All geometric statements are unchanged; the bridge refers to CompactCarryFast instead of CompactCarryAudit. The runner first checks the arithmetic bundle separately, then builds the same literal endpoint using the already compiled arithmetic result. This avoids invoking the previous heavier audit and measures the two stages independently. The source bundle uses seven targeted Mathlib imports instead of full Mathlib through PairIncidenceArithmetic and CompactCarry; exact import sufficiency and peak RSS must be verified in CI. No claim of actual savings until measured. This is not a shortcut around the official resource limit: the final submission still needs to meet its whole-proof resource bound.

Pinned sources:
- ResearchVerification/Friedland/PairIncidenceArithmetic.lean 3d81317c3a523b908cdc76ba7c70cdcd950e4486
- Friedland/Workstreams/SQUARE-H2/2026-12-13/submission-kernel/ClosedSchurCore.lean 8b98514b65eae97cc26a1acb9a559e8a100ec88b
- Friedland/Workstreams/SQUARE-H2/2026-12-13/compact-carry-generation/CompactCarry.lean 7eb2ed9a62a4de6fe10a63ed82270198a869190e
- Friedland/Workstreams/SQUARE-H2/2026-12-13/submission-kernel/CompactCarryFast.lean 54ab4c96a941aafb76e8b7405c2ed77e1134aafe
- Friedland/Workstreams/SQUARE-H2/2026-12-13/next-submission-integration/ExactCostBridge.lean 015fa9360ab2f4211e31802150dfe75ed4f463f6
- Friedland/Workstreams/SQUARE-H2/2026-12-13/next-submission-integration/CompactScheduleBridge.lean 54465993a4ce03a4c4fec3ff8d7d5e2d1f2fad83

All active old source and proof data remain unchanged. No official submission.