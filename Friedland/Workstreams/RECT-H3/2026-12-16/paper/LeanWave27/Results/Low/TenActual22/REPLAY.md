# Twenty-two genuine A10 seeds and two compact A7 reproofs

The 1,414-node constructor DAG proves exactly the 22 a=10 keys given by tenChecked27. In addition, it gives short seven-row terminals (39,40;130) and (70,72;240) using the same tiny AOP base, without importing either large Fourier certificate. Those two are alternate derivations of known results; do not count them as newly solved dimensions. All new theorems use the genuine finite-dimensional tangent bridge and produce integer-grid witnesses.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
