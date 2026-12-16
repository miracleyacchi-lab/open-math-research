The theorem grid_of_independent_blocks permits each block to have its own unrelated full-row-rank prototype over any nontrivial ZMod p. The modulus need not contain the n-th roots and n need not divide p-1. Lift each block, intersect the resulting principal opens over ℂ, then construct a literal tangent witness at s*n points by simultaneous Fourier interpolation; finally use the existing official grid bridge. The only substantive hypotheses left for a given use are the explicitly stated projected rank witnesses for the chosen coloring. This module is not itself evidence of a particular numerical example.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
