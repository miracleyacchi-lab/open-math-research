# Rectangular H3: paired-receiver receipt checks

This packet continues item 4 (`PaperRows.smallWide`) only. It does not
change the H3 statement, its grid bound, the proof for the already closed
(15,66,118) pilot, or any other PaperRows item.

## Dependencies and verification

- Prior shared certificate construction and exact format archives: commit
  `5f6dd3ddb39aa2f739c062c079a1be37e5c2655d`, adjacent
  [paired-general packet](../PaperProofFromH3-Row4PairedGeneral/README.md).
- Fixed proof of the first format (`GridSpan 15 66 118 593`): commit
  `5d394d4766b157fef9d9323c43d51434dda02142`,
  [pilot packet](../PaperProofFromH3-Row4PilotComplete/README.md).
- Replay in the project toolchain using the predecessor's compiled
  dependencies. Compile `VERIFIED.md` sources in import order with
  `lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean`
  with their dependencies on `LEAN_PATH`, then run `leanchecker -v MODULE`
  independently. Check `sha256sum -c SHA256SUMS` from this directory.
- Raw audits and generated data in `Replay/` are not claims of Lean
  verification; see the per-module replay logs for the precise Lean result.
- This is not a Left to Solve submission and does not claim official
  checker acceptance.

## Result

- For `(16,71,131;689)`, `ordinary_receiver0` concludes a
  `PairedReceiptCertificate` for receiver 0. It combines all 44 seats
  in one parameter space, 1,120 actual raw columns and 112 actual
  masked combination columns, their matching 1,232 third labels,
  and arbitrary-point physical readback. No separate local tuple
  is mistaken for the common tuple. This closes one receiver, not
  the entire format; the common `GridSpan` theorem needs all 16.
- A common third-axis recipe has passed on receivers 0–2 (typed exact
  3,752 labels); receiver 0 matches the predecessor list at each
  individual index. For the exact same receiver-0 chart, strict plus
  independent replay took 8.739 + 19.465 s with the compact recipe
  versus 24.466 + 34.835 s with the previous one. This measures those
  two modules only, not end-to-end project or queue time.
- For `(17,71,128;722)` receiver 1, seat 36, the explicit archived
  29×29 residue array is full rank. This exact matrix claim does not
  include its equality to the shared-chart evaluation.
- Item 4 remains open, and 3/13 PaperRows items have all-domain
  Lean verification. The closed `(15,66,118;593)` pilot remains
  the only paired format with a complete `GridSpan` in this series.

[Batch ordinary-receiver proofs and normalized two-ticket certificates](../PaperProofFromH3-Row4BatchReceivers/README.md).
