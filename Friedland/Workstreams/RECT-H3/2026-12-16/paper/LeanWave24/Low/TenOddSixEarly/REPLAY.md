# First axis 10: odd widths at short gap six

`ten_odd_six_initial` proves every odd width from 11 to 27 at c=b+6 by a single checked (10,11,17;52) seed and exact endpoint plateau lifting, not by separate tensor rank computations at intervening widths. `ten_odd_six_iff` proves that the entire odd-width gap-six class is exactly equivalent to the still unformalized literal seed (10,29,35;141), whose stable plateau has no upper width limit. The global ten-row short residual list decreases from 31 to 30 by removal of (11,6), conditional on the earlier checked (10,4) removal already being used.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
