Checked arithmetic reductions only, not an H3 or GridSpan proof:
in the strict ceiling and sharp budget case S≤6, and S≤4 when c≥L+3;
if c≤L+2 then b≤2a−2 under the stated head assumptions.
The first budget inequality cannot hold for a non-maximal third axis
w≤p<c at the expected ceiling rank with q≤p. All exact hypotheses
appear in SharpPencilCore31.lean. Lean 4.33.1; no Mathlib import needed:
    lean -j1 -M1400 -DwarningAsError=true -o SharpPencilCore31.olean SharpPencilCore31.lean
    LEAN_PATH=. leanchecker -v SharpPencilCore31
