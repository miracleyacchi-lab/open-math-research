# Low-import extension for any prior pointwise exclusion

For arbitrary G, Exit G records the residual pointwise implication.
exit_eq proves exactly Exit G = Exit (Extend G), with no soundness
premise on G: each newly removed point has a genuine grid certificate.
The added tests try all six orientations of the tariff and mixed
mosaic, plus the strict denominator-through-four theorem. Any hit on a
later point of the same critical plateau may be used. extend_interval
identifies the exact finite search interval. splice permits substitution
into any previously established H3 reduction expressed via this exit
predicate; it does not assert that any residual has been proved.
critical_mosaic_13 covers each c from 107 through 111 at (a,b)=(13,13).
Requires mosaicEnds34.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early35Extension.olean Early35Extension.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
