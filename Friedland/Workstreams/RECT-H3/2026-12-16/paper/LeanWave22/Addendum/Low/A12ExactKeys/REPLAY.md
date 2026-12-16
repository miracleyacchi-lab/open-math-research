# Exact 12-row residual after removing (12,3)

`ShortKey12_12_3` consumes the checked literal `GridSpan 12 12 15 59`; `twelve_third_key` is an exact equivalence deleting the key (12,3) and `twelve_third_key_count` certifies 69 residual keys, from 70 after the Wave20 pencil gate. This asserts no additional key.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
