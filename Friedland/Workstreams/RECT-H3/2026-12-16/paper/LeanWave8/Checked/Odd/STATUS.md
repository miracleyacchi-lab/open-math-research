# Wave 8 verified: the disjoint paired proof, through GridSpan

All nine modules below passed on Lean 4.33.1 with mathlib
0df444a360eaa60ab8c11dca51a86af692955474, at -j1 -M3072
-DwarningAsError=true. Each final audit permits only
propext, Classical.choice and Quot.sound. Replayed test logs are included.
Previous workstreams were not changed.

Direct imports, in replay order:
1. MarkMatrix: RadialRank, RankOpen, GaleCells.
2. NormalSum: MarkMatrix.
3. DoubleGale: NormalSum, OverlapWitness.
4. SinglePivot: DoubleGale.
5. NormalSets: SinglePivot, PivotLines.
6. GenericPivots: NormalSets.
7. SetPivot: GenericPivots.
8. PairedTransport: SetPivot, OverlapLift.
9. OddClosedLarge: PairedTransport, OddSmallResidue.

Mathematical output:
- The full marked spaces are exact kernels of literal radial and marked
  derivative equations. The ordinary receiver sums have the expected
  dimension whenever the receiver direct test passes.
- The one-row receiver-plus-pivot kernel is linearly equivalent to the
  pivot intersection. The common open simultaneously has radial
  dimension 2m+1, mark dimension 2, all ordinary receiver direct tests,
  the actual overlap, and one-relation receiver-plus-pivot kernel
  dimension at most 1 for every injective placement.
- The exact Kneser transfer yields a genuinely disjoint placement with
  two independent pivot restrictions. Its conclusion is the literal
  two-relation matrix witness, not auxiliary independent subspaces.
- OddClosedLarge.odd_shared_large_grid verifies GridSpan at the critical
  count for strict formats a >= 5, E=L+2, a+b=2m+1, m>=9, b>=m+2.
- OddClosedLarge.odd_second_grid_except_small verifies it for all strict
  formats a >= 5, E=L+2, a+b odd except the single format (6,11,43).
  That one format is separate (root workstream); this snapshot contains
  no finite tensor tests to establish the unbounded family.

The a=4 odd layer, other deficits, and the unrestricted official
rectangular H3 conclusion are not consequences of these nine modules.
There are no draft Lean files in this final path; all nine newly
created sources are verified. Failed intermediate elaboration logs
and independent unrelated scratch were not added to the source set.
