# Exact 10-row list after its first and third short keys

`ShortKey10_10_3` consumes the independently checked literal `GridSpan 10 10 13 42`. It removes exactly key (10,3) from the earlier 33-key list after key (10,1) was removed. `ten_two_key_count` certifies 32 remaining keys. The geometric theorem `ten_even_third_through_fourteen` proves the third short gap at even widths 10, 12 and 14 by using the initial seed and the genuine width-two lift twice. It makes no claim for later plateaus, odd widths, or all rectangular H3.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
