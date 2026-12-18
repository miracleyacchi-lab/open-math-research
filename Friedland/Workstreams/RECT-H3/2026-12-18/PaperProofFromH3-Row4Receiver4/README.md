# Rectangular H3 item 4: paired receiver 4

Only the paired NEAR12 format (15,66,118;593) is in scope. The 39 seats
have 27 ordered columns each. There are 27 unit-only seats and 12 mixed
seats. The 1,053 physical tangent rows are 965 unit rows and 88 donor
combinations; the 12 mixed seats include 42 successor-reserved rows.

The receipt check is on label/descriptor data, not 1,053 separate
rank computations. The proof uses generic unit and frozen-nested local
witnesses and then a simultaneous nonvanishing argument. The literal
third projection is checked on the designated exterior labels.
At a general common raw point, rank is read back using the actual
quotient projections, not by assuming third coordinates stay axes.

`SplitReceiverExport175` factors out the repeated step from a polynomial
joint matrix, a genuine origin readback and nonzero chart guards to a
certificate valid at a later shared point. This shorter adapter is
used for receiver 4. The proof does not change any other PaperInputs row.

See the strict Lean and independent kernel logs beside each proof,
dependencies in Replay/dependencies.md, and SHA256SUMS.

`SplitReceiverFamily175.grid_of_receiver_exports` proves the precise
final implication for this format: if every receiver supplies a
`ReceiverExport` over the same raw variables, all fifteen can be made
ready at one shared point and the integer-grid `GridSpan` statement follows.
This implication is verified, not a substitute for the remaining
per-receiver exports. Separate successful specializations alone do not
satisfy its hypotheses.

## Verified endpoint

`receiver4_full_slice` proves the entire 7,788-dimensional physical
slice for receiver 4 on one actual tuple. `receiver4_single_guard`
also packages the arbitrary-point readback for later joint assembly.
The individual slices 0 through 4 are closed for this one format.
The remaining ten slices, any missing exports for earlier slices,
and the full family instantiation remain open. This is not closure
of item 4 or submission of official H3.

[Receiver 5 Lean sources and exact replay](../PaperProofFromH3-Row4Receiver5/README.md).
