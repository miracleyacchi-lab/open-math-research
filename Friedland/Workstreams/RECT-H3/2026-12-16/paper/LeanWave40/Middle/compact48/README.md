# Proof-carrying packed board fields

A list of natural words contains a 24-bit claim header, then 39-bit
chart headers followed by 45-bit tiles. Decoding stores a, b and E;
both maximal critical plateau endpoints and R are recomputed by Lean.
Good.project checks the ceiling by two inequalities, obtains the exact
point configurations by the previous split-board geometry, then
projects them to every third dimension from lo through hi. Theorem
project is the pointwise lookup interface for lists, and merge joins
two proved lists. No property of the encoder is assumed.
Imports Early38SplitBoard.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early48Compact.olean Early48Compact.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
