# From 57 to 56 outstanding early keys

after18_iff under RectangularH3.Middle29.Early applies the checked grid18
terminal and the included trim32 lemma to the roster outstanding.drop 2, definitionally
the same proposition as Remaining31 in Early31Wing (which defines
pending31 := outstanding.drop 2 and Remaining31 by that same quantifier).
after18_count checks the remaining key count. This removes (18,20,26)
without requiring the entire upper and lower atlas in memory. The 56
other keys, deficit endpoints and out-of-wing branches are not claimed.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early33Trim18.olean Early33Trim18.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
