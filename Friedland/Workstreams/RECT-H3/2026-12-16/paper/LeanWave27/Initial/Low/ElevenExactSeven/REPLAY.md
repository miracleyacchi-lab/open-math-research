# Exact 11→7 short-axis roster

Uses the already verified literal seeds from AopGrid11C and the previously proved 55→11 wrapper ElevenResidualAop26. The old 55 is definitionally the previous stage's roster. The theorem eleven_seven_iff26 is the exact equivalence and eleven_seven_exact26 is the kernel-checked surviving list. Each (b,d) stands for (11,b,b+d), not (11,b,d). No assertion about the long axis or the remaining seven witnesses in this module.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
