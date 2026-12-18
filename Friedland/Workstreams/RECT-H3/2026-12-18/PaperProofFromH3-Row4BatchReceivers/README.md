# Rectangular H3, item 4: batch receiver proofs

Pinned predecessor:
`1d02efbbe40b23765fa2cedd65aa1a1703973ff3`, see
[previous receiver proofs](../PaperProofFromH3-Row4PairedReceipts/README.md).
The closed (15,66,118;593) paired pilot and the first proof of receiver
0 in (16,71,131;689) are reused unchanged. This packet does not modify
the official H3 statement or claim official checker acceptance.

`Proof/` contains only modules with successful strict Lean compilation
and independent kernel replay. `Replay/` includes check logs, generators
and arithmetic data. The generators are not trusted proof procedures.
The relevant proof obligations are actual tangent membership on the
shared raw variables, exact readback, local full rank and a common-open
argument combining receivers, not the counts of generated candidates.
Compile in import order with the pinned project toolchain, using
`lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean`
and then `leanchecker -v MODULE`. Verify `sha256sum -c SHA256SUMS`.

`Draft/` is excluded from the verified record. It retains mechanically
generated Lean sources whose dependent checks have not finished.
The ordinary generators use the receipt and bank ledger from the fixed
[paired-general packet](../PaperProofFromH3-Row4PairedGeneral/README.md).
The exception generator uses its pinned Seat36Geometry and
ExactSeat36Modular inputs, not a new choice of rank witness.

The generated ordinary-format source ends at
`PairedOrdinaryGrid188.ordinary_format_grid`. This theorem requires
the fifteen receiver certificates in addition to the previously
verified receiver 0. Its appearance in Draft is not a closed format.
For a compact checkpoint, see VERIFIED.md and the ledger.

[Follow-up receiver and bounded-grid proof](../PaperProofFromH3-Row4OrdinaryGrid/README.md).
