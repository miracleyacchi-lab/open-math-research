# Exact removal of the new third-axis charts from the deficit endpoints

unplaced_iff proves DeficitEnds a b iff the remaining Unplaced a b
after the earlier simple, Wide and Rebate tests, direct Height (all strict inputs, reduced denominators ≤4), and the
Mosaic search. upper_after_mosaic and wing_after_mosaic transfer the
result to all the appropriate original grids. The wing equivalence still
requires Interior a b; the residual has not been declared true.
Depends on mosaicJoin34, priceEnds33 and WideAllThird35.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early34Ends.olean Early34Ends.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
