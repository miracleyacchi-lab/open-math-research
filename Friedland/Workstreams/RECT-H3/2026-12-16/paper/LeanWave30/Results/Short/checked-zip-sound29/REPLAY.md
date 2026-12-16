Connect the packed transpose checker to Anchor.Good over GF(5). This proves the literal full projected tangent matrix has a right inverse for each accepted character. No independent randomness or rank assumptions occur in this bridge. The assumptions cover the original weight function, positive factor dimensions, 0<s+f≤12, a≤n, and the checked finite certificate. A concrete global GridSpan also requires the proofs of every character check and the final common lift.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
