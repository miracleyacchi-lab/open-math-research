# Paired physical + Padé checkpoint: 968
Seal at 17:45 JST: `20261221T084551Z-checkpoint.tar.gz` sha256 `45402916e2dcc1a518f8c5ed749ec7eb2a239cbe0356dceaa7aa074d7312cb31`. Outer/inner manifest and clean additive restoration passed without Lean replay. The reproducible padded rows, recurrence, observer, boundary, and timestamped guards are in `Next968/`. Six modules are exact previous receipts; seven newly accepted here: total strict 37.946s, independent 46.130s; shared wait 656.995s, measured hold 84.632s, separate. Across both tranches, 13 paired checks: strict 56.766s/K 79.734s, shared wait 1140.619s/hold 137.590s, max RSS 3,302,772/2,849,928 KiB. Numerical generation of next 1000 took .312s, not proof.

`Next968/Source/G29C968Actual.lean`, Strict 3.919s / K 5.883s, standard 3 axioms:
```lean
RectangularH3.Krylov.TemporalCompact01L.first_nine_hundred_sixty_eight_actual_joined :
    G29Temporal32At936_01L.at968Last = (exactScaled^968).mulVec actualInitial ∧
      ∀ k<968, observed968 k = moments exactScaled actualObserver actualInitial k
```
`Next968/Source/G29C968Prefix.lean`, Strict 3.439s / K 5.852s, standard 3 axioms:
```lean
RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix968_physical
    (k : ℕ) (hk : k < 968) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k
```

First 1,041-dimensional bank: 1,114 actual moments remain through index 2081, 35 windows with final26. A simple 35×136.500s extrapolation is ~79.6 min *pure checking* at 936→968 rate, excluding variable shared wait, final consumer and other seven banks. It is not a wall ETA. Old-route all-bank volume after accepted968: 14,388 observations, 454 bank-local windows if no alternative evidence; no new determinant, no new accepted local block (34/38), no GridSpan and no new official exclusion. Further 1000 partial acceptance requires terminal Actual+Prefix before advancing the endpoint.
