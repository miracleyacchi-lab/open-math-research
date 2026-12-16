# Forty-four actual short-axis grid witnesses from one tiny shared base

The two typed DAG modules A/B prove the split-route hypotheses for 19 and 25 distinct a=11 keys, respectively. There is no search or matrix reduction in these modules, only small constructor applications shared in the DAG. The route soundness machinery, the verified 12×12 base inverse, and the exact grid bridge then produce all 44 actual GridSpan proofs at the critical ranks. No additional leaf type or numerical determinant is needed.

The roster wrapper uses the exact previously checked 55-key definition (same filter expression as Wave25) and removes only proved keys. It states an arbitrary-list two-way reduction and a kernel-checked explicit 11-element remainder. The 11 remaining keys are not asserted closed. This is for the short-third-axis roster only, not the full first-axis 11 H3 branch.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
