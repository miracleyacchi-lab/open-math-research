# Exact upper wing late residual and actual projected witnesses
For Wing, i.e. 13≤a≤24 and a≤b≤64, survivors_iff is equivalent to all
of DeficitEnds a b. The independent omission theorem omitted_grid
constructs the literal GridSpan witness when 2L≤c+5, E≤3b and E does
not occur on the list, at any c in the corresponding rank plateau.
A survivor must have E≥L+7, admit neither full integer-layer division
by a−2 nor 2R on an even first or second axis. It is not a counterexample.
The printed list is computational accounting only: for each pair a,b
the final integer is the sum of 2^E over the E values; the third
component is the length. Priority goes to the exact Lean predicate,
not the interpreter output or the statistics.
Imports Early39Merged, Early39Limit, CascadeGrid40.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early47Wing.olean Early47Wing.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
