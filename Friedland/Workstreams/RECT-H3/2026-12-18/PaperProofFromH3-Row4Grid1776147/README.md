# Rectangular H3 item 4: format (17,76,147)

The complete (17,76,147;798) format is independently kernel checked in `PairedCatalogGrid191`: all 17 certificates are joined in one polynomial configuration, and its integer witness is at the exact critical rank.

Previous packet: [shared single-ticket proof and receiver 0](../PaperProofFromH3-Row4CatalogLean/README.md),
fixed at `3cb9ba6f9076cfdace067fc6c851b62579b9105f`. No previously verified proof was modified.

We bundle the independent six-stage scripts per receiver; each verified
bundle is checked by strict Lean as well as a fresh independent replay.
From receiver 2 onward, the bank proof shares the raw-label array and seat
lookup, and reuses the proved unit-label length. The bundle generator
checks that the removed duplicate data are exactly the same. No rank matrix
is recomputed and no trusted native evaluator is introduced.

Only the files in Proof are verified. Draft files are not evidence of
closure. Item 4 and the full official H3 theorem remain open. No changes
to item 13 and no official submission.

[Follow-up: checked proof scope for the (16,78,139) format](../PaperProofFromH3-Row4Grid1678139/README.md).
