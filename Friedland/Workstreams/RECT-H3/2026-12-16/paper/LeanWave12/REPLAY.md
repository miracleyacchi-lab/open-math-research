# Build and replay

Use the earlier pinned Lean 4.33.1 / Mathlib. Build separately with
lake env lean -j1 -M3072 -DwarningAsError=true -o Module.olean Module.lean.
Start with MatchingSliceMatrix, MatchingSliceRows, MatchingSliceLayout,
MatchingSliceGlue, MatchingSliceBudget. MatchingCases is lightweight;
build MatchingCovers, MatchingMultiples, MatchingMargin and
MatchingPerfect independently. Build MatchingNondivisibleFamily after
MatchingSliceBudget. The exact root dispatch is separated from the
large certificate stacks. Build ShortSevenCases and ShortSevenCertificate
as an independent checked certificate.

The exact numeric source capsules preserve module-list replays and
SHA-256 manifests; see the matching Wave 12 archive. Source arithmetic
and record families do not run the Lean proof inside Python. Any
unchecked fixed case or paper route is explicitly marked.
