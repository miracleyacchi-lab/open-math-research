# Definitional check of the ten-row narrow roster

This module reimports the frozen Wave21 integration only to check that the slim Wave23 expression is definitionally equal to the exact predecessor list `SubmissionWave21.after_10_10_1_3`. The equation itself is proved by `rfl`; none of the Wave23 short cases has to import the higher-memory audit module.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
