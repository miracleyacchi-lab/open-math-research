# Exact reduction from 29 A10 keys to 7

Using the checked ten_checked27, the list tenOld27 (definitionally tenRoster25) is reduced to the exact seven (b,d=c-b) pairs in ten_remainder_exact27. The logical equivalence ten_roster_iff27 works in both directions. New proofs of any remaining keys only improve this roster via further separate reduction.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
