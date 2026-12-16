# Actual marked layers at arbitrary integral height

For j≥2, w≥2j+1 and y satisfying jw=j(2j−2)+y, the two- and
three-pane charts give actual owner/tangent arms with charges 2j and
3j, respectively. Combine them for any pane length l≠1. The geometric
mark_height theorem glues this side to an actual pure rectangle at
the exact inherited arm counts. Neither abstract rank nor independent
arm choices on the two sides are assumed. Depends on Early34Mosaic,
Early35Unit. This is not by itself a closure of the residual.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early36Hinge.olean Early36Hinge.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
