Strict rectangular target for all first dimensions 10 and 11 and arbitrary
second dimension b and third dimension b<c≤a+b−2. This is a short-side
corollary, not a long-axis result. The argument derives the upper bound
rather than requiring it, and invokes the actual closed GridSpan families.
No finite computations are re-run in this wrapper.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
