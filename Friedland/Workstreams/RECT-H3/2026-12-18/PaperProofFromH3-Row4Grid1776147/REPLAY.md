# Reproduction

Lean 4.33.1 (core 819816b2e0a3bf405af45ae5c7af2491d8f5bee6);
mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Use the frozen parent
proof and its verified imports. Compare SHA256SUMS; no Draft directory
belongs on the verified load path.

To regenerate bundle R1 apply the archived bundle.py to the directory
with the six original receiver files in the parent (no flag). For
receivers R2–R16 add `--share-raw`. Apply the original ordinal
and actual-geometry proof modules before the bundled receive proofs.
Each module passes `lean -j1 -M3350 -DwarningAsError=true -o M.olean M.lean`
followed by `leanchecker -v M`. Keep one heavy compiler at a time.
The stage timing log separates strict and independent durations
and peak RSS. It does not include lock wait, proof development, or Git I/O.
