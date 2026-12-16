# Updating the middle wing without reloading its rank tables

Middle36.WingJoin.Older has the right side of Early31Wing.official_iff_57,
by definitional unfolding only. reduce_wing rewrites it with the 18×20×26
certificate, the executable filter on every remaining early key and on
all strict triples outside the wing, and the exact filtered endpoint
predicate for the low deficit. current_of_previous is a splice function,
not a claim that the old graph was reimported in this module. The
printed bool census is computational only. Depends on Early33Trim18
and Early35Run.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early36Wing.olean Early36Wing.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
