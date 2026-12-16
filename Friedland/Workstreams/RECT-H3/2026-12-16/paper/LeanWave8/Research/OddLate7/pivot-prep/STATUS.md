# Checked prerequisites for the disjoint pivot-line bridge

All modules compile on Lean 4.33.1 with mathlib
0df444a360eaa60ab8c11dca51a86af692955474, -j1 -M3072,
and warningAsError. The logs record exactly standard axiom dependencies.
- RankOpen imports ContactColumns and Mathlib.LinearAlgebra.FiniteDimensional.Lemmas.
  Actual polynomial matrix rank >= any one specialization's rank on a
  principal open, via a fixed projection onto that specialization's image.
- AnnDimension imports NodalGeneric and Mathlib.LinearAlgebra.FiniteDimensional.Lemmas.
  Literal Ann equals the kernel of the truncated derivative/radial test
  when the two chosen scalar anchor coordinates are nonzero; the lower
  bound follows by counting rows, without assuming generic independence.
- RadialRank imports AnnDimension. There is a principal open of radial
  surjectivity (distinct basis pairs), and its kernel dimension is ab-r.

These are separate from the frozen 7-module overlap snapshot. The bridge
still has to glue checked dimension and rank-open lemmas to literal
one-relation Gale tests. A useful route is:
1. obtain a common configuration with the overlap witness, exact radial
   kernel dimension, all m-mark tests direct, and each marked kernel
   exactly two-dimensional. The latter lower bound is AnnDimension; a
   two-coordinate injective decoder at an actual appended point gives one
   upper-bound rank witness, transferable to all labels by relabeling.
2. In this configuration, each overlap receiver gives an intersection
   with the pivot of dimension >=1. Independent incidences in the checked
   overlap witness imply disjoint intersections. Since the pivot has
   dimension 2, both lines have dimension exactly 1.
3. The kernel of a one-relation test on one receiver plus the pivot is
   linearly equivalent to their intersection (projection onto the pivot,
   using receiver directness). Using the witnessed rank in step 2 and
   symbolic relabeling yields rank opens for every receiver. Intersecting
   these opens keeps those kernel dimensions <=1 simultaneously. The
   universal lower bound then gives line dimension exactly 1 everywhere.
4. Invoke prior verified PivotLines over the m-subsets of nonpivot labels.
   Reindex a disjoint two-line choice into the actual two-row Gale test
   needed by OddPairOnly. This final step is not proved in this wave.
