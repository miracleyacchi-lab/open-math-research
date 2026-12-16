# First-axis 11 seed at (13,15)

The new theorem RectangularH3.QuotientBinary.seed_11_13_15 has type GridSpan 11 13 15 58. It uses the literal binary witness in the Data module and checks 85 quotient rows of 15 target coordinates in nine shards. The old-coordinate checks and all bound checks are also formal. The checker on the final theorem reports only [propext, Classical.choice, Quot.sound]. No Python search routine is trusted. The auxiliary JSON describes the discovered factors.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
