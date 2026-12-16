# 12 rows, even width, third short gap

The checked seed (12,12,15;59), matching at width 14, and the certified two-plane pencil at width 40 give every even width in 12–16 and 40–60 at c=b+3. The exact equivalence `twelve_even_three_iff` reduces this complete parity/gap class to exactly five literal seeds at widths 18, 22, 28, 62, and 130, at ranks 93, 116, 151, 353, and 760. The seed at width 130 covers the entire remaining infinite tail if supplied. None of those five seeds is asserted by this packet.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
