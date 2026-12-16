# Exact removal of first-axis-ten key (10,1)

`ShortKey10_10_1` consumes the independently stored rank-38 literal from the A10 packet; it does not repeat exact arithmetic on its witness. `ten_first_key` proves the exact residual equivalence after removing key (10,1) from the Wave20 PencilWide list. `ten_first_key_count` computes 33 remaining entries in Lean. `ten_even_first_through_twelve` uses the same seed, exactly at odd-third-axis ((10,10,11)), and checks the width-two geometric continuation to ((10,12,13)). No additional earlier or later plateau has been asserted.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
