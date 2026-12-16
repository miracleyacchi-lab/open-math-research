# Genuine integer-grid seed (9,25,29;107)

The entire canonical witness `QuotientBinary.seed_9_25_29` has been checked by Lean 4.33.1 with only propext, Classical.choice and Quot.sound. The 118 quotient rows are split into 17 thin check modules; the eight auxiliary dependencies are already frozen in Wave25. This packet proves the actual seed, not yet the convenience wrapper with the combined prior routes. Substitution into the previous checked theorem `nineTwo25_literal` (before `nineTwo25_iff23`) reduces that exact two-key roster to the separate `GridSpan 9 51 52 217`. Likewise `nine_odd_gap4_iff25.mpr` applied to this seed covers the entire odd gap-four family. The wrapper is not claimed compiled unless its own receipt exists.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
