# Three-row ribbon of unbounded denominator

Let s≥0 and q≥(s+1)(s+2)+1. The three-row core has p=q+s owners,
third width q−1 and y=q−2s−3. It is assembled from s+1 balanced widths,
using each actual outside label, then raised to any a=3+q k.
In RectangularH3.Middle35.Ribbon, cell proves the unequal-height
Fits criterion when q≤a, q−1≤b and (qa−p)b≤p(a−2)+qR. grid applies
for c=qn, pn≤R without requiring p to divide R. ten_sample gives
the concrete GridSpan at (13,39,410) and the exact expected rank 452.
This is an unbounded general family with the stated shape constraints;
it does not claim the unrelated denominators. Dependencies: mosaicJoin34,
Early35Unit, WideSparse33 and WideHeight34.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early35Ribbon.olean Early35Ribbon.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
