# G29 physical checkpoint 1000 (accepted) → 1032 (generated only)
`20261221T092022Z-checkpoint.tar.gz` SHA-256 `2844d87feaff8f634aa0eb9cca177f6ac5375f0290f8a1d16838ebc179f7fbf3`; outer and inner hashes checked and independently extracted to a scratch directory with additive restore successful. Full 13 module 968→1000: Strict55.889s/K80.957s, shared wait1225.562s/hold137.953s, RSS3302952/2850652 KiB. Two old accepted data chunks reused, not rechecked. Eleven new modules Strict54.569s/K73.298s, wait1065.387s/hold128.825s. Observer aggregate 18.228/11.903s and propext/Quot.sound; leaves not re-evaluated there.

`Next1000/Source/G29C1000Actual.lean`: Strict3.629s/K5.908s, standard three axioms:
```lean
RectangularH3.Krylov.TemporalCompact01L.first_one_thousand_actual_joined :
    G29Temporal32At968_01L.at1000Last = (exactScaled^1000).mulVec actualInitial ∧
      ∀ k<1000, observed1000 k = moments exactScaled actualObserver actualInitial k
```
`Next1000/Source/G29C1000Prefix.lean`: Strict3.632s/K5.802s, standard three axioms:
```lean
RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix1000_physical
    (k : ℕ) (hk : k < 1000) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k
```
The first exact determinant of size 1041 still needs 1082 moment equalities through 2081 (34 local windows including last 26). At recent pure rate 136.846s/window, these account for roughly 77.5 minutes pure checking only, not a wall ETA and not the other seven banks. Old-route remaining across all eight would be 14,356 observations if the seven other prefixes remain unconfirmed. 34/38 blocks unchanged, no new determinant/GridSpan/official cut.

`Next1032` uses the frozen exact1000 predecessor and was only generated (.282s). Source manifest SHA256 `2c8555576f0fa82486e6fcb478c35d123618fed63f37429c198623c2e29fdd22`; BATCH.json SHA256 `8bb3161451e8ce6a1550c24a8696b5fe7b2370fe52b68e60ef61e329ab329d2a`. No run, zero receipts. First module `G29C1032Words0` under sole existing lock, then Collection0, Data, five proof packs, RowsAll, ObserverAll, Core, Actual, Prefix. `run-all.sh` starts unchanged Lean caps. No active worker. To restore on clean environment use sealed1000's restore.py first, preserving the recorded directory names and dependency overlay.
