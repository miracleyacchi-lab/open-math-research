# First axis 10, odd gap six opening width 11

Baseline: e955d67edd514a8915cc89b6e0694d4e329201ec.
The literal theorem `QuotientBinary.seed_10_11_17 : GridSpan 10 11 17 52` checks the 58 binary quotient rows and packed label-product identities, not an unchecked external result. Source input, transposition and coordinate bounds are merged into one input module, then row obligations go through bounded independent windows.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
