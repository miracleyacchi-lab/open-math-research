# G7/G8/G2 • P28 (2320)
 
No new official exclusion. No wing verification or accepted source replay. These artifacts concern actual original donor labels, not an arbitrary replacement graph. Strict and independent acceptance is indicated solely by *.accepted seals. A source without a seal is not a Lean/kernel result.

## Actual projector
ThirdG8OccupiedPrefixLedger2320 and ThirdG8CalibratedFullCover2320 retain each original prefix's exact zero/nonzero branch, rank pair and raw slot loss. For every original bad roster of positive fixed rank with block-star support as required by the cover, one fixed finite chart reconstructs its projectively normalized form and original vectors. Its ledger accounting gives 
`m_leaf + Σ loss = r*(A+B-r)-1 + s*(A+B)`.
ThirdG8ActualRawProjection2320 applies the finite rational projection theorem to only active charts whose denominator is nonzero and parameter count strictly below raw slots. The resulting nonzero polynomial vanishes on the original raw bad roster, **provided** exact occupied-code strict loss `r*(A+B-r)-1 < Σ loss` holds on the chosen Gate. It does not require strict inequality on vacuous codes, and does not prove the actual Gate-wide bound.

## Single bridge
ThirdG8SingleBridgeKernel2320 computes the fiber-product dimension for `f x = g y`: `dim ker + finrank (im f ⊔ im g) = dim A + dim B`. Ambient bridge dimension is deductible only after adding the rank deficit exactly once. Neither end assumed onto. Rational chart draft ties this to the pivot of the joined original matrix `[F |-G]`, adding only non-pivot coordinates on literal sum labels.

## What remains
- Bind actual positive-rank physical pivots to all masked block chart paths; actual rank increment and local branch loss must refer to the same original prefix. A chart count alone is not the G8 dimension bound.
- Exact G8 rank-stratum inequality on those paths; flat branch charge helps only under the physical rank-recursion and flat-rank hypotheses. Low rank and the parity correction are not closed.
- Connect both bridge maps from the same original incidence coordinates and establish their summed-image rank deficit fits the available gap margin. Count rank-two right loss 3, not 4; require no blanket bridge surjectivity.
- Derive literal G2 zero specialization, not a surrogate matrix: `Function.Surjective ((g9LiteralStarMatrix x y base extra order picks).map (eval (fun _ => 0))).mulVec`. Old radial/cross factorization is conditional. No general G9 GridSpan or new official cut follows yet.

Paper-source pin for comparison: 507ce481057cbbc7cb896c6c7a3988204be386f1, Friedland/Workstreams/RECT-H3/2026-12-15/all-equality-layers/PROOF.md, and parity-free-star-routing/PROOF.md and star-boundary-routing/PROOF.md in the same workstream. E=t(L−t+1) of that G9 route is not the condition c−L=3.

Replay only absent seals using verify-sequence.sh under original shared guard, unchanged Strict/independent limits. No previous accepted file is regenerated.

Exact hBudget type (free variables use the consumer's namespaces and instances):
```lean
∀ (M : Matrix I J K) X Y,
  M.rank = r → G7OriginalDiagonal M X Y →
  G7OriginalBlockStar M part sel X Y → Gate M X Y →
  ∀ (a : K), a ≠ 0 → ∀ (row : Fin r ↪ I) (col : Fin r ↪ J) (cost : Fin s → ℕ),
    G8OccupiedLedger (a • M) row col part sel X Y cost →
    r * (Fintype.card I + Fintype.card J - r) - 1 < ∑ j, cost j
```
The current ledger records exact intrinsic prior ranks, but its existential tag proposition alone does not promise that the particular selected prior minors are nonzero. The cover construction chooses valid pivots; exporting those guards is necessary for a rank-recursion proof on the tagged ledger. Therefore the above conditional theorem is not evidence of that inequality for every unguarded tag. The intended follow-up is either a guard-enriched calibrated output consumed by the same projection proof, or a budget proof trading on additional supplied physical pivot guards, rather than silently inferring the guards from rank alone.

### Verification records
| Accepted module | Strict seconds / peak KiB | Independent seconds / peak KiB |
|---|---:|---:|
| ThirdG8OccupiedPrefixLedger2320 | 2.810 / 2421992 | 3.488 / 2102732 |
| ThirdG8CalibratedFullCover2320 | 3.453 / 2446632 | 3.437 / 2111280 |
| ThirdG8ActualRawProjection2320 | 3.749 / 2524416 | 3.481 / 2191132 |
| ThirdG8SingleBridgeKernel2320 | 3.329 / 2219044 | 3.230 / 1910672 |

Audit: standard three axioms at most, exact lists in Strict logs. Remaining `PhysicalRankGrowth`, `ActualNextPivotStratum`, `RationalBridgeLift`, `FlatPathBudget` source revisions are **pending**. First attempts diagnose elaboration/lint; latest corrected sources were not accepted or replayed as if accepted. Last attempts to acquire the shared lease ended with exit 75 (not a mathematical failure). Source snapshots accompany the diagnostic logs. Guard remains unchanged.
