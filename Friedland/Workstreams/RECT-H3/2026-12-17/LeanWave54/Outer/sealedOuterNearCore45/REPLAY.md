# Replay: OuterNearCore45

1. Verify the source packet using `sha256sum -c SHA256SUMS`.
2. Select Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6).
3. Run, from this directory, with LEAN_PATH unset and the existing
   lock/host headroom guard on shared machines:

```sh
lean -M512 -j1 -DwarningAsError=true --root=. -o OuterNearCore45.olean OuterNearCore45.lean
```

The source imports implicit Init only. No Mathlib checkout or local
Lean dependency is needed. The original guarded receipt is included.
It checked all five declarations; it is not independent replay,
and no official checker call has taken place.
