# Checked interval transfer for mixed ribbons

Theorem Middle37.Sample.all_intervals uses a proved GoodList of
rows; for each member and every integer in the stated interval
it supplies the strict domain, exact critical rank and the genuine
GridSpan via geometric projection. lookup gives a verified Boolean
lookup mechanism for any such roster. This module alone is the
generic proof; the literal roster is separate. Depends on
Early37RibbonCell.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early37Rows.olean Early37Rows.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
