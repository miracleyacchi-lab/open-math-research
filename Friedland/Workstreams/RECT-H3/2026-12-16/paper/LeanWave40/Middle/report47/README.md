# Computational accounting for Middle47.survivors

The first collective #eval in Early47Wing ran beyond pretty-printer
capacity. This module prints the same 558 rows individually without
re-elaborating any witness. A tuple (a,b,n,w) says the residual list
for a,b has n elements, whose distinct deficit bits form the integer w.
The observation is separate from the coverage theorem omitted_grid and
does not count as a proof of any positive residual.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early47Report.olean Early47Report.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
