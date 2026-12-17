# Wave 105: exact third-gap shortage and bounded residuals

The third gap is `c=a+b+1=L+3`. Write `R` for the same critical ceiling as the literal upstream target, and `D0=2a+2b−1`.

## Strict Lean and kernel replay succeeded

- `Canonical/ThirdOwnerArithmetic105.lean`: the owner-shortage condition `R<ct` is **equivalent** to `ab+2≤tD0`, not just to a weaker asymptotic estimate. For the canonical even-side-width constraint `2t<a` (proved from the lower canonical budget in Wave104), the shortage forces `2t+1≤a≤4t−1`, `(a−2t)b+2≤t(2a−1)`, and `b≤4t²+t−2`. The proof uses the exact ceiling and product inequalities, not a rank search.
- `Canonical/SmallCanonicalEnum105.lean`: row-by-row kernel-checked arithmetic remaining lists for the thin positive layers t=2 (6 shapes) and t=3 (24 shapes). With the preceding bounds, the lists exhaust the thin cases in these layers. The row tables assert arithmetic only; neither a new split route nor the final GridSpan proof is inferred from this table alone.
- `Pointwise/ThirdPointwiseMaskChunk018Rfl.lean`: 32 additional literal finite donor masks checked against the existing W103 actual GridSpan terminal. The external dimension-key audit checks disjointness from the previous 603. The count is now 635 of 7,995, not the full finite region.

## Still open

No full release field or planned work bundle is newly closed by the archived checked portion: 3 of 13 unconditional fields; 76 planned work bundles. The t=2/t=3 geometry and exact remaining dispatcher are in Drafts, separated from checked results. The finitely bounded low-layer lists do not establish the general t case. More radical packet allocations remain numerically feasible without a checked end-to-end Lean witness.

## Proposed reduction, not submitted

See [the local verification receipt](SubmissionDryRun/STATE.md). An official **reduction** pass, if obtained, would allow four new open children rather than prove H3. No upstream PR was opened.
