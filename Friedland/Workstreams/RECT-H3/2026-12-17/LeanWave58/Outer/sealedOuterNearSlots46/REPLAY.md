# Replay

Verify the manifest with `sha256sum -c SHA256SUMS`. Use Lean 4.33.1
(819816b2e0a3bf405af45ae5c7af2491d8f5bee6), from the source-only packet:

```sh
export LEAN_PATH="$PWD"
lean -M512 -j1 -DwarningAsError=true --root=. -o OuterNearCore45.olean OuterNearCore45.lean
lean -M512 -j1 -DwarningAsError=true --root=. -o OuterNearSlots46.olean OuterNearSlots46.lean
```

On a shared machine, use the existing serialization and headroom
guard for each start. The original run used the already verified
Core object and compiled Slots only. The packet does not claim a
clean end-to-end rebuild, independent kernel replay, or official
checker acceptance.
