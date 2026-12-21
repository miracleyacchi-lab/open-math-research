# 1032 paired physical and Padé endpoint
Seal: `20261221T094458Z-checkpoint.tar.gz`, SHA-256 `c6739d5cec6bc97396fbeac2908578e1301be38200bc3ef5e35b02683ec17621`. Archive hash, inner hashes and fresh/additive restoration checked. Valid physical predecessor 1000's source and objects were checked by hash only. No earlier proof replay and no 1064 verification. Interim 18:36 was only four of the same modules; it does not add four new receipts to the following thirteen.

All 13 new modules passed Strict22 + independent K. Aggregate pure Strict54.790s/K82.409s, shared wait814.600s, guard hold138.232s; peaks3304832/2851156 KiB. The final Core/Actual/Prefix acquires waited 7/9/8ms, respectively; wait time is distinct from proof time. Source/object pins and exact guard logs in `Next1032/ACCEPTANCE.tsv`, `Next1032/OBSERVED.log`, and `Next1032/log/`.

`Next1032/Source/G29C1032Actual.lean`, Strict3.697s/K6.335s, standard 3 axioms:
```lean
RectangularH3.Krylov.TemporalCompact01L.first_one_thousand_thirty_two_actual_joined :
    G29Temporal32At1000_01L.at1032Last = (exactScaled^1032).mulVec actualInitial ∧
      ∀ k<1032, observed1032 k = moments exactScaled actualObserver actualInitial k
```
`Next1032/Source/G29C1032Prefix.lean`, Strict3.360s/K6.238s, standard 3 axioms:
```lean
RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix1032_physical
    (k : ℕ) (hk : k < 1032) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k
```
010 first residual still needs 1,050 physical moments (33 windows, last26). Extrapolation at this 137.199s *pure accepted-check* window is about 75.5 minutes, excluding all shared wait, transport/final determinant proofs and other seven banks. Old-route all-bank burden as yet measured only in first bank would be 14,324 moments if all other physical prefixes remain unconfirmed. 34/38 unchanged; accepted temporal endpoint is not a determinant, local surjectivity theorem, unconditional GridSpan or official cut. Next only through a source generator based on `Next1032` (do not relaunch its queued checks); earliest full 1064 proof still pending. Exit0 and sole guard idle.
