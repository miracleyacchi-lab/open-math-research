# G29 accepted physical and Padé checkpoint at 1064
`20261221T101214Z-checkpoint.tar.gz`, SHA-256 `b488e3e0846b593a39481fd809b9470c122743642ca847aa2e009ddc952bb73d`. Outer/inner hashes and additive restoration in a clean directory checked. No previous source proof replay. Strict≤22 and K≤17 were both enforced per module with unchanged -j1/-M3350, warning-as-error, shared guard and memory floor. 13 new modules: Strict66.001s/K94.952s, wait828.481s/hold162.189s, peaks3,307,068/2,852,496 KiB. Exact logs, object and source hashes: `Next1064/ACCEPTANCE.tsv`, `Next1064/OBSERVED.log`, and `Next1064/log/`.

`Next1064/Source/G29C1064Actual.lean`, Strict5.182s/K7.422s and standard 3 axioms:
```lean
RectangularH3.Krylov.TemporalCompact01L.first_one_thousand_sixty_four_actual_joined :
    G29Temporal32At1032_01L.at1064Last = (exactScaled^1064).mulVec actualInitial ∧
      ∀ k<1064, observed1064 k = moments exactScaled actualObserver actualInitial k
```
`Next1064/Source/G29C1064Prefix.lean`, Strict5.064s/K7.623s and standard 3 axioms:
```lean
RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix1064_physical
    (k : ℕ) (hk : k < 1064) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k
```

First residual 010 still needs 1,018 physical moments through index2081 (32 windows, final26). Recent pure-check extrapolation 32×160.953s ≈85.8 minutes, does not include shared waiting, terminal consumers or other banks. 34/38 blocks unchanged; no new determinant, unconditional GridSpan or official cut. 011 historical spatial prefix remains 320/1042, not temporal. Sole runner ended exit0, continuation guard idle, next1096 generated only under the separate source-only manifest; no new window was checked.
