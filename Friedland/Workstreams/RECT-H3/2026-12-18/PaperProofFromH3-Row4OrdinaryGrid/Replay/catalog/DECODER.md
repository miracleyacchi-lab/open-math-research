# Lean draft: checked catalog decoding interfaces

No new `GridSpan` theorem or independent kernel pass is claimed by these
interfaces. They do not import the ordinary size-specific receiver proofs.

- `PairedCatalogDecoder189.lean`: consumes the verified APIs in
  `PairedTaggedClose188`, `PairedBankRaw187`, `SplitUnitRankTemplate168`.
  A single sum decoder constructs the seat matrix, ordered row expression and
  raw tag. Generic unit and bank algebra supplies local rank and arbitrary-point
  column projection. Tags evaluate to the correct physical vectors when marked
  raw, otherwise the exact survivor index is extracted. Receiver assembly
  checks alignment against the supplied ordered raw receipt only once.
- `PairedCatalogRaw189.lean`: consumes the verified APIs in
  `PairedUnitRecognition186`, `PairedUnitOrigin186`, `PairedSeatCertificate186`.
  A concrete instance supplies plain arithmetic interval and paint metadata
  and at most one extra terminal band per owner. The candidate function is not
  required to equal the roster inverse: checking the two literal bounds in
  a band is what justifies its physical owner. A zip check on natural labels
  certifies the raw rows, preserving the same third label and common chart.
- Next integrate `CatalogRawBands.zip_tangent` as `rawOrigin` in
  `catalog_certificate`. Build `maskedOrigin` using the exact bank's survivor,
  its aligned frame, original third evaluation coordinate, and
  `catalog_combo_origin` in `PairedCatalogAdapters189.lean`. Then populate
  `BankOK`, receipt permutations and finite tag/label equalities for a
  non-pilot single-ticket format. The imports and definitions in these
  drafts still need strict Lean and independent kernel runs.
