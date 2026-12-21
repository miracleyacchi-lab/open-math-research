# G29 physical and Padé checkpoint 1096
Archive `20261221T103448Z-checkpoint.tar.gz`, SHA-256 `a158757b8358ffce0a779b5394f4d28856ce6873bfa0aa864f54be20091143c6`. Archive/inner hashes, clean additive restore passed. Formal Strict≤22 and K≤17, -j1/-M3350 and memory guard maintained. 13 new modules, previous 1064 imported without replay: Strict59.074s, K90.482s; wait664.421s and hold150.687s separately, max RSS3314164/2859796 KiB. Source/object/log pins `Next1096/ACCEPTANCE.tsv`, `Next1096/log/`.

`Next1096/Source/G29C1096Actual.lean`, Strict4.686s/K7.252s, standard three axioms:
```lean
RectangularH3.Krylov.TemporalCompact01L.first_one_thousand_ninety_six_actual_joined :
    G29Temporal32At1064_01L.at1096Last = (exactScaled^1096).mulVec actualInitial ∧
      ∀ k<1096, observed1096 k = moments exactScaled actualObserver actualInitial k
```
`Next1096/Source/G29C1096Prefix.lean`, Strict3.419s/K6.859s, standard three axioms:
```lean
RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix1096_physical
    (k : ℕ) (hk : k < 1096) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k
```

Still 986 physical moments to first determinant (31 windows, last26). Pure checks at this last window rate total about 77.3 minutes over 31 windows, excluding guard and other 7 banks plus final consumers. The remaining old-route volume would be 14,260 total if other physical prefixes remain unconfirmed. 34/38 unchanged; no det, GridSpan or official cut. 1128 generated only (.298s), resume first `G29C1128Words0`; manifest/BATCH hashes in `GENERATED-PINS-1128`. Sole lock idle. Separate Fourier bridge source audit does not count an alternative verified endpoint.
