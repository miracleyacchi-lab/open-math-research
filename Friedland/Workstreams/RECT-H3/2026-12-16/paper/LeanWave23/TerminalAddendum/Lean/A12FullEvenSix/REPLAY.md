# First axis 12: all even widths at short gap six

`twelve_even_six_all` proves `GridSpan 12 b (b+6) (expected 12 b (b+6))` for every even b≥12. The genuine initial witness is (12,12,18;65). Every other requested first width in this parity/gap class satisfies the fully formalized pencil gate. The general short plateau lift extends these seeds across all widths. The finite check here certifies only the routing of the integer key list, not any additional tensor rank hypothesis.

`twelve_sixth_key` removes (12,6) from the prior 69-key shortlist. `twelve_sixth_key_count` proves the new count 68 in Lean. This closes one entire parity/gap family, not the arbitrary rectangular H3 theorem.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
