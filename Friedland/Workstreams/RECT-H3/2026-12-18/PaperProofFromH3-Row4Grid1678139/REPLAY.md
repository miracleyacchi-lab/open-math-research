# Reproduction

Use the pinned Lean 4.33.1 and mathlib dependency closure of the parent
packet. Check SHA256SUMS against this directory. No Draft directory
belongs on the verified import path.

Emit the full (16,78,139) receipt with the parent emitter. Its SHA256 is
`3fb960132fda37584c5bb2ca21c26c6a81c9bbea9d052c30e157f325ffaf3047`.
Its regenerated shared input modules match the checked copies after
removing the receipt SHA comment (the checked copies used a receiver 0
subreceipt). Reuse the checked copies and then generate
the new receiver sources with Replay/prepare.py (pass receiver indices
1 through 15). Pass `--coverage-dir` and `--bank-dir` pointing to the archived copies
of the pinned generators. Reuse the original checked
shared input, bands, and receiver 0 instead of the regenerated copies.
For a smoke check run each new module with
`lean -j1 -M3350 -DwarningAsError=true -o M.olean M.lean` and
`leanchecker -v M`, then check the final grid module. Run at most one
heavy process at a time. Each log has time and peak RSS separately.
