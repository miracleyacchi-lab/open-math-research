# Exact 11-row residual after removing (11,1)

`ShortKey11_11_1` consumes the checked literal `GridSpan 11 11 12 46`; `eleven_first_key` is an exact equivalence deleting the key (11,1) and `eleven_first_key_count` verifies the new residual count of 57, starting from 58 after the earlier (11,8) deletion. It makes no claim for any later unchecked key.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
