# Independently checked second early-roster cut

Middle29.Early.after14_count and fiftyseven_to_fiftyfive remove
(14,29,35) using the genuine binary reflected terminal. The prior
(18,20,26) five-field terminal remains part of the composed equivalence.
Precisely 55 entries of the 57-key list remain after these two cuts.
They are obligations, not known failures, and this is not the entire
H3 residual. Imports EarlyRev14_29_35W32Grid and Early33Trim18.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early37Trim14.olean Early37Trim14.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
