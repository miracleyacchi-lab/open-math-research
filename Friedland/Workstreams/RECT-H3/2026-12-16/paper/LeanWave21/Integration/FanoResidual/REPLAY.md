# Exact three-plane residual in Wave 21

Direct inputs Wave21Residual and PencilTriGate are pinned in INPUTS.sha256; the independently checked six-module Tri geometry packet has SHA256SUMS digest ecb50dda0752e6744e3e237da571ef7405839d3743c12d181156bfa87f08a5d6. Use Lean 4.33.1 / mathlib 0df444a360eaa60ab8c11dca51a86af692955474, leaving the built Wave21Residual and Tri modules on LEAN_PATH.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean -j1 -M6000 -DwarningAsError=true --root=. -o PencilTriResidual21.olean PencilTriResidual21.lean
    leanchecker -v PencilTriResidual21

Each of narrow_tri_iff, near_tri_iff and long_tri_iff is an exact biconditional; the reverse direction uses the actual checked grid theorem when Tri.Certified holds, and the carried residual hypothesis otherwise. with_tri21 keeps the small branch interface S unchanged, so it can follow independent small-list updates. It introduces no rank, regularity, or positional assumption in the original top-level statement. The equality neither proves the still-open residuals nor changes any original definition.

tri_separates_old checks that (7,19,33) belongs to the 3-plane gate but not the 2-plane even-axis gate, 2-plane+singleton odd-axis gate, or earlier single-slice matching gate. This arithmetic check witnesses separation from those three predicates only, not from all known routes.

Independent leanchecker replay passed.
