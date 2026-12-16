# Friedland rectangular H3: Lean Wave 14

**Status:** the strict all-parameter official statement is not yet Lean-proved.

## Exact remaining obligations
`Integration/Wave14AfterFourRows.lean` proves `H3Exact ↔ AfterFourRows`, using the existing checked proofs, actual six-orientation zero-excess matching, and the whole checked four-row first gap. This is a reduction, not a proof of all fields. It separates:
1. The two explicit short-third seeds `(7,39,40;130)` and `(7,70,72;240)`.
2. A short-third eight-row list of nine positions after earlier rank and matching proofs, and the short-third start certificates with first axis at least nine. For each fixed first axis, the checked key type gives a finite bound independent of the second axis. These are not nine exceptions to the conjecture.
3. Near-diagonal and long-third residual actual GridSpan theorems after the checked regions have been removed.

## Implemented work
- **Near, a=4:** the entire first gap `c=b+3` now passes at the official rank `2b+1` for every `b≥4`. Wave 14 closes the two last residues, without finite enumeration. The non-square pure case handles a receiving group containing the original spare; the mixed case verifies both local kernels, then uses one common rank open and an actual third-axis frame. The transport work constructs the integral pair stage after parity adjustment; it does not construct the preceding star/triple stage or their joint geometric realization.
- **Positive excess:** the donor-budget specialization, genuine two-stage weighted perturbation and simultaneous assembly into `GridSpan` are checked conditional on one actual local receiver+constraints rank witness for each receiver. The tilted-space projection and outside-label selection are separately checked. The specific linkage of these to the entire local matrix is still an open Lean step, not a verified positive-excess closure.
- **Seven-row seeds:** new actual owner and donor-block checks are separate from raw packed inverses. A checked block does not prove the entire tangent map of either seed.

## Preservation
Verified mathematical source, hashes and replay notes are in this folder; larger generated certificate source and drafts are kept separately in the Wave 14 source capsules. Earlier commits and sources are unchanged. Checked results use standard Lean axioms only. All checks separated local algebra and small matrix partitions; the official all-parameter proof remains open.

At the final freeze, 2 of the nine eight-row seed goals had passed Lean end to end; 7 remain in this seed route. See Short/VERIFIED.md and its raw audit logs.
