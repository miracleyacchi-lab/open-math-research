# H3 Wave 17: one actual projective chart

Verified Lean 4.33.1 work on PROJECTIVE_RECORD, after Wave 15–16
local construction and fixed-output annihilator proofs. Compile gate was
-DwarningAsError=true, -j1, -M3000. Source packet contains only the source,
axiom logs, dependency order and hashes.

## Strongest exact statement

RectangularH3.Projective.projective_common_chart:
the literal block chart has one parameter choice with invertible ambient
basis, selected basis, and every quotient frame at which its **actual full
marked-record differential** is onto, provided each output separately
admits a full row rank witness for its displayed local matrix. The separate
parameter witnesses may differ. There is no extra shared-position or
cross-block independence hypothesis. This is not a statement that the
local witness obligations have all been discharged from (P).

- ProjectiveCompletion and ProjectivePrescribed: an independent outside
  owner family of the correct size extends to an actual invertible basis;
  arbitrary prescribed surjective blocks killing these owners have the
  exact kernel, not just the expected dimension.
- ProjectiveBlockChart: combines these columnwise charts with actual
  owner factors and one ambient basis, verifies both inverses and the
  precise kernel support for all columns together.
- ProjectiveAdjugate and ProjectiveCleared: exact cofactor clearing and
  polynomial-curve derivative identity for the genuine owner quotient,
  including the determinant derivative's frame term.
- ProjectiveExclusive: there is no cross-output contribution from
  actual owner movements and the tested row gauges. The other output
  coefficients vanish before and after multiplying by the basis inverse.
- ProjectiveAllTarget: intersection on a common parameter space after
  proving actual compatibility through exclusive outputs.
- ProjectiveRawChart, ProjectiveRawExclusive, ProjectiveRawMap and
  ProjectiveCommonRaw: one concrete polynomial family of arbitrary column
  bases, actual owner factors, selected basis and output frames. The
  stored row-arm velocities preserve the actual selected marks. The
  actual chart implies cross-output compatibility, so it is no longer a
  hypothesis in projective_common_chart.

## What remains

1. Compose the Wave 16 one-output witnesses from (P) with these exact
   raw operator entries, using selected-coordinate changes and legal
   velocity spanning. This must establish localRows surjectivity for each
   output on this exact chart, not just a rank count.
2. Extend the basis-chart derivative to the nonlinear full-domain map
   and prove dominance in characteristic zero; kill the marked radial
   directions, then connect to HIGHER's unconditional contact/incident
   exclusion. The shared specialization does not by itself imply these
   geometric conclusions.
3. Prove the exact numerical cover and literal GridSpan. No official
   target, full PaperInputs field, or format count has been closed here.

Pinned sources: integration 406860f29b06ae98dba887dbedf753496ea0803d;
TWENTYFIVE fc29f194675232a073a87817aef5ecbf99bffc40, PROJECTIVE_RECORD.md
§§1–4. Current main baseline d0d806720d50 (Wave 16).
Earlier Wave 15 and Wave 16 checked sources were not changed.

## Replay

Place prior Wave 15–16 Projective modules and their Contact dependencies
in LEAN_PATH and use the project's Lean 4.33.1 / Mathlib environment.
From the mathlib checkout, D is the absolute copy of this directory:

    export LEAN_PATH="$D:${LEAN_PATH:-}"
    while read -r m; do
      lake env lean -M3000 -j1 -DwarningAsError=true --root="$D" \
        -o "$D/$m.olean" "$D/$m.lean" || exit 1
    done < "$D/BUILD_ORDER"

All individual compile logs include the standard-only Lean axiom audits.
They are not official verifier or submission results.
