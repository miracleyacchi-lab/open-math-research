# Short critical plateau: only the active seed is needed

`PlateauActiveRoute` computes the earliest usable width on the current critical-rank plateau from the two width parities and the exact offset. The equality proof and the geometric lift are symbolic. In particular, broken or unchecked seeds on earlier plateaus are irrelevant whenever the active first width satisfies the previously proved matching or simultaneous pencil gate. The theorem `grid_of_active_seed` accepts any genuine grid witness; `grid_of_active_covered` chooses between the two analytic gates. The included strict ((11,64,67;337)) example uses the known matching at width 60, not a new finite rank certificate. The active gate does not discharge the residual keys whose own plateau starts are still open.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
