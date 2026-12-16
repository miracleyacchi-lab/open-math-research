# Small exact AOP route for (9,25,29;107)

The already proved packed seed has a cheaper second arithmetic derivation: `SplitRoute26.route_9_25_29` checks 182 distinct typed nodes, built only from the same four leaf templates as the Wave25 (9,51,52) route. The first split is 29=13+16, 107=48+59. No extra matrix data, no unchecked arithmetic and no full-rank claim solely from route arithmetic. The same generic soundness theorem converts both routes to actual integer-grid witnesses, independent of the heavy packed witness. The arithmetic route itself has only propext.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
