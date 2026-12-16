Mixed-radix GF(5) verification without a supplied permutation. In a weight class h, number the rows h+n*t by t. All occurrences of the inner inverse width and of the t-th right-hand-side digit are checked in Lean. By reversing all three coordinate indices, the mixed-radix address q is sent to abc-1-q; a certificate checked for character h'=(abc-1-h) mod n therefore also covers h. This is a genuine factor-coordinate permutation, not a claim that equal row counts imply equal ranks. This lemma only handles free orbits without fixed anchors; the anchored procedures are unaffected.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
