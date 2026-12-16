# All 55 residual keys of the first-axis 11 short list

AopRoute11D27 is a shared 1,231-node constructor proof. All leaves use the already-checked Wave26 semantics; no new numerical rank assumption or general-position assumption is used. AopGrid11D27 proves the six remaining keys (80,82;422), (114,118;614), (137,139;735), (240,246;1312), (351,355;1917), (418,420;2280) as genuine GridSpan. ElevenRosterClosed27 applies the earlier exact reduction to prove every key of the 55-list. The 59-key unfiltered statement and full short-width propagation are separate wrappers. No arbitrary long-axis conclusion is claimed.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
