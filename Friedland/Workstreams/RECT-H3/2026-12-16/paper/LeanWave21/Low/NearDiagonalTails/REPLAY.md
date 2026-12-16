# Further uniform stable tails near the diagonal

Both theorems specialize the fully budget-checked `doubled_budget_tail` and use exact arithmetic, not certificate search or a table of widths.

- For every odd first axis (a\ge7) and each (1\le q\le4), let (u=a-q-2) and (e=((a-1)/2)(a+u-2)). Then the expected-rank grid witness exists at ((a,b,b+u)) for all (b\ge e) with (b\equiv e\pmod 2).
- For every even first axis (a\ge6) and each (1\le q\le2), let (u=a-q-2) and (e=\lfloor((a-2)(a+u-2))/4\rfloor). The same conclusion holds for all (b\ge e) with the same parity. The proof accounts for the possible remainder two; it imposes no exact-divisibility condition.

These are width-unbounded tails in one parity per chosen gap. They are not complete proofs of every admissible width, and they do not delete previously uncovered small-width keys by themselves.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
