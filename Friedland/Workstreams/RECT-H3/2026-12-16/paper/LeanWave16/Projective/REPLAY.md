# H3 Wave 16: projective quota, chart and moving-quotient rows

**M / Lean** 
- ProjectiveCyclic and ProjectiveQuota give explicit cyclic visit allocation, possibly with unequal or zero lengths, and exact integral allocation under the three cuts in PROJECTIVE_RECORD (P).
- ProjectiveCharts obtains a genuinely shared-frame, all-input-column one-output NoList realization from the arithmetic conditions, including the visit embeddings and identifications of retained coordinates. No rank or genericity input was added to (P).
- ProjectiveFactor and ProjectiveAnnihilator recover a selected scalar list from legal row tests and prove that the actual dual coefficient array for a single output is zero under the frame, owner, moving-mark and row-gauge equations.
- ProjectiveJet and ProjectiveMoveDual derive the coefficients of literal moving-owner product velocities in an invertible basis chart. The quotient first derivative is FQ-QVJ. Exact multiplication modulo epsilon squared proves that all moving products are killed simultaneously. Separate frame changes force QU=0; basis kernel support gives actual owner coefficients; a single product velocity gives exact quotient orthogonality. basis_support assumes the explicitly displayed kernel property for QG and right inverse GG'=1.
- ProjectiveGauge proves the row-gauge equations arise from actual precomposition fixing every selected shared cell with the specified evaluation coordinates. No movement of an abstract assigned quotient vector is used.

**O / not claimed.** The packet does not construct the full rational
parameter chart, intersect the genuine output tests across one global
family, prove dominance/contact exclusion, or yield a literal GridSpan
in a full PaperInputs field. No count of newly proven full formats is claimed.

**Sources.** Pinned integration 406860f29b06ae98dba887dbedf753496ea0803d.
TWENTYFIVE fc29f194675232a073a87817aef5ecbf99bffc40, especially
all-first-axes-from-25/PROJECTIVE_RECORD.md §§1–4. Verified prior
sources and exact current Foundation context from main
e1f0bb15264c5; no earlier module was modified.

**Replay.** In Lean 4.33.1 and the project's Mathlib, place the Wave 15
ProjectiveShared import closure and the previous ContactOpen and
ContactColumns modules in LEAN_PATH. From the Mathlib checkout, with D the
absolute copy of this directory:

    export LEAN_PATH="$D:${LEAN_PATH:-}"
    while read -r m; do
      lake env lean -M3000 -j1 -DwarningAsError=true --root="$D" \
        -o "$D/$m.olean" "$D/$m.lean" || exit 1
    done < "$D/BUILD_ORDER"

Each .log is an individual compile's axiom audit, not an official checker
verdict. No Mathlib DualNumber import or external numerical test is needed.
