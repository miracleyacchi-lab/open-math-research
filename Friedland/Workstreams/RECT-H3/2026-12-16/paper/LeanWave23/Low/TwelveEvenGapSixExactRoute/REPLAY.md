# a=12, even width, gap six: exact single-seed criterion

`twelve_even_six_iff` proves that the entire infinite even-width family at gap six is **equivalent** to the single literal seed `GridSpan 12 12 18 65`. This consumes no numerical seed file. It checks only the relevant arithmetic keys: the two further routed keys at b=24 and b=88 meet the verified simultaneous-pencil gate. If the seed is supplied, `twelve_sixth_key_of_seed` also removes (12,6) from the exact prior shortlist; the new arithmetic length is 68. No completion of the single literal seed is asserted by this router.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
