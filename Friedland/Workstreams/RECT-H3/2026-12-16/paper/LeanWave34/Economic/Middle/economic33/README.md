# Exact H3 reduction with both orientations of the tariff

RectangularH3.Middle33.official_economic33 proves H3Exact iff
SmallRefined21 and the three original minimal branches, with the new
Economic33 discharge gate (bidirectional tariff, either Wide pair test,
or a same-rank third-axis lift of DirectedGeneral32). Every gate has a
real GridSpan proof. normalize33 proves that for strict triples the
larger-looking same-rank lift of their union gives exactly this criterion;
retain_shear33 proves that the preceding sheared filter is retained.
with_short_economic33 allows composition with the separately checked
small_refined_iff_five32 without importing two literal-heavy object graphs
into the same module. Neither the small residual nor the three large
branches are asserted complete.
Requires priceGate33, pairNormalization32 and ShearResidual32.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early33Official.olean Early33Official.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
