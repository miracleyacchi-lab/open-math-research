# First axis 10: all even widths at short gap four

Baseline: e955d67edd514a8915cc89b6e0694d4e329201ec.

`ten_even_four_all` proves `GridSpan 10 b (b+4) (expected 10 b (b+4))` for every even b≥10. The genuine initial witness is the independently checked (10,10,14;44). The only other needed first widths in the given parity/gap are covered by the analytic pencil theorem. A kernel-checked list-membership fact routes each such seed to one of these two options. The established width-two short-axis induction covers every intervening or later width. There are no finite-rank extrapolations.

`ten_fourth_key` removes exactly the key (10,4) and `ten_fourth_key_count` checks 31 global ten-row short residual keys, previously 32. The entire first-axis-10 and overall rectangular H3 theorems still require other seeds and constructions.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
