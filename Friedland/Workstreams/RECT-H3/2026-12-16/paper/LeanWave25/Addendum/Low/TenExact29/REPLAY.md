# Ten-row roster

Apply the existing odd-gap-six terminal at 29 and the earlier two roster equivalences, without repeating their grid proofs. `ten_roster25` gives the two-way reduction of TenPrior (32 keys) to `tenRoster25` (29 keys). This records an exact list update, not a new mathematical family. Baseline 1227d0efd8a1a8ce87509def2cefa29814147747.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
