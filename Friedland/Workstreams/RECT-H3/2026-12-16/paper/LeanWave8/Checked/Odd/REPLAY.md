# Replay

Build this source set with the Lean 4.33.1 and pinned mathlib environment
of the preceding waves, using the direct dependencies in STATUS.md.
The required checked modules from Wave 7 are OverlapWitness, OverlapLift,
OddSmallResidue, RankOpen, AnnDimension and RadialRank. The earlier
required imports include GaleCells and PivotLines; their original
sources and logs are preserved.

Compile in the listed order. For each module, using a source/output
directory already included in LEAN_PATH from the mathlib environment:

    lake env lean -j1 -M3072 -DwarningAsError=true --root="$S" \
      -o "$S/$M.olean" "$S/$M.lean"

Run one module at a time. The checks do not enumerate tensor formats or
use native decision procedures for the general witness. Final theorem
audit: OddClosedLarge.odd_shared_large_grid and
OddClosedLarge.odd_second_grid_except_small, both in namespace
RectangularH3.Four (the file/module prefix is not part of the declaration
name). SHA256SUMS authenticates all source and companion log files.
