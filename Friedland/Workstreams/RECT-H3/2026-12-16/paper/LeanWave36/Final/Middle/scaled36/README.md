# One true ribbon part at arbitrary integral slope

For j≥2, d=2j−2, n≥1, l+s n=q, l≠1, w=n j d, w≥2j+1 and d+l≤w,
Middle36.part gives the actual ribbon of height 2j with nominal
density (jq+s)/q and j l owners. The proof uses the pure square
(jn−1,jn+1) and the marked pane theorem at the inherited source
charge, and proves the exact cost equality with no geometric premise.
This part still has to be combined with other parts to reach jq+s
owners. Depends on Early36Hinge, WideRibbon36 and WideSparse33.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early36Scaled.olean Early36Scaled.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
