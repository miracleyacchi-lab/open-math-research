# Narrow FIRSTAXES follow-up after accepted P4

No new grid computation was started on an unverified residual endpoint.

## Pair (4,4)
`FirstAxis44Empty1949.lean` checks that `Strict 4 4 c` and the actual latest P4 scope are contradictory. Its exhaustive strict widths are 5,6,7,8. Widths 5,6 have expected rank 8 and deficit L+2; the accepted P38 theorem already excludes both. Width 7 is the accepted P4 singleton. Width 8 has expected rank 10; the exact Boundary.Matching.Gate hits because maxOwners=1 and 16=10+1*6. The consumer follows the actual ancestor scope, not an approximate residual catalogue. This is only a classification of already effective reductions, not an additional official cut.

## Candidate (4,6,9;13)
The predicate is tested on one candidate only: `FirstAxis4691104Live1949.lean` checks the prefix, then `FirstAxis469P4Live1949.lean` reconstructs all actual P37, P38, P0, and P4 Scope+Cap. Expected rank advances 13→14 at the next width, and deficit 11 is distinct from L+2=10. The remainder inequality fails (8>5); ordinary odd/mixed Pencil guards fail in this literal configuration. None of these arithmetic observations is alone a P4-live theorem.

Only after actual paired P4 liveness, prefer a directly factored 39-word per-row packed certificate over rebuilding a dense 216×247 input matrix. The old 447 wide checker requires the generic k*49<8192, false at k=247. The exact physical tangent row contains 3·13 terms; using the original tangentMatrix_action and mod-5 factors lowers the per-digit bound to 39·16·7<8192, so the original kernel-only pack uniqueness works. No probability, no new generator search, and no general a=4 restoration are planned.

Checkpoint 20:09 JST: none of these three follow-up tickets had been dispatched.
The proposed classification, P37/P4 membership and Cap are not counted as accepted.
The only new official FIRSTAXES removal in this packet remains the verified (4,4,7;9) singleton.
No 469 geometry/certificate was produced in this packet.

| Source | SHA-256 | Guarded ticket |
|---|---|---|
| FirstAxis44Empty1949.lean | 9a1ccdc16ddce949f85410b9c29729566cc5c626272fc29f94bedc3b9331f079 | g9-FirstAxis44Empty1949-9a1ccdc1-1949-r2 |
| FirstAxis4691104Live1949.lean | 402d6c80660f1e3fa55a5a1f0331249357cfd5ef9397fc371df3f74c0dd761fd | g9-FirstAxis4691104Live1949-402d6c80-1949 |
| FirstAxis469P4Live1949.lean | e1e66bc5b1bb1f2e96b7fa2815d8adfcbc78252d9892959d21cdace30c36c706 | g9-FirstAxis469P4Live1949-e1e66bc5-1949 |
