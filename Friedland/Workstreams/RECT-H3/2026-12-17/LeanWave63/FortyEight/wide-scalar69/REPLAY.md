# Replay

Check SHA256SUMS. Use Lean 4.33.1 and the pinned Mathlib, rebuild project imports from their strict source manifest, then with the built library/project imports on LEAN_PATH:

    lean -j1 -M3130 -DwarningAsError=true --root=. -o WideScalar69.olean WideScalar69.lean

Where the base Mathlib cache lacks PDeriv.olean, prepend the existing compatible overlay. Initial memory headroom for the recorded single serialized job was at least 4,450,000 kB. The .olean SHA256 documents the original output only.
