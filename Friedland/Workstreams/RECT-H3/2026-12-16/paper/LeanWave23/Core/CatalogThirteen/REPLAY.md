# Exact finite Steiner catalog gate
Base verified on GitHub at e955d67edd514a8915cc89b6e0694d4e329201ec. Use Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474, with previously built Wave 22 module outputs on LEAN_PATH (including the OneTailExact/w22-four/w21-four/w18-gap4 dependency paths for the combined top-level import). The direct sources are pinned in INPUTS.sha256.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M6000 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

All three new modules passed Lean, the standard-axiom audit, and independent leanchecker replay. No finite tangent rank was computed.

The gate checks any list of candidate head indices s, with t=3s+1. A concrete CatalogSound proof must supply a real positive-head triangular Design for every entry. The upper third workspace has 3*n coordinates with n=(c+2)/3; the proof projects to c at the same rank. The two leftover widths use p=(a−t)%3 and q=(b−t)%3; the exact prior residue theorem is used with no surcharge for p+q≤2, and the explicit p+q surcharge otherwise. Orders are tried in all three orientations. The singleton catalog [4] checks t=13 using the verified cyclic design.

with_catalog23 is parametric over the unchanged or independently updated small residual S. It removes only certified parameters in the larger short, near and long branches and preserves the exact H3 biconditional. This is a sufficient test and an exact residual interface, not an unconditioned proof of the remaining H3 branches.
