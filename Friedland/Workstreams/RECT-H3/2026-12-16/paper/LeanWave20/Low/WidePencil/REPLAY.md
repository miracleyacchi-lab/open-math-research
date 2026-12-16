# Verified rectangular extension and three-axis pruning

Use Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474. This packet follows the Wave 20 square pencil packet (SHA256 of its SHA256SUMS: 7e680ef008cb05e49091a44bcd9b1c1310c4d3ae0a00c7b37c4755b242f799ec), not the Wave 19 unchecked drafts. It imports only PencilPairsLocal from that packet; the other three square source hashes are included for provenance, not as mandatory dependencies. Other direct inputs and the original PencilHeadCuts are pinned by INPUTS.sha256. Use the existing verified builds for those imports and their transitive dependencies on LEAN_PATH.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M4100 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

All seven modules compiled with warnings as errors and were replayed individually by leanchecker. The printed audit for the exported statements lists only propext, Classical.choice and Quot.sound or subsets of these. The direct dependency assertions above are not a claim of fresh independent rechecking of every historical import graph. No official checker result is asserted.

The standalone import PencilWideResidual exports RectangularH3.ShortPencil.Wide.narrow_iff, the exact equivalence for the old NarrowAbove residual. It does not import Wave20Exact, Wave20PencilGate, or any other new aggregation module. For near/long regions, use certified_grid; it takes a single Certified proof, without a separate Strict argument. Gate, slots and Certified are executable Nat predicates. Their Lean meaning is proved, not inferred from any table.
