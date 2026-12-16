# Projective marked chart — Wave 18

Compile on Lean 4.33.1 / pinned Mathlib, LEAN_PATH including previous
Projective Waves 15, 16, 17 (including ProjectivePrescribedFrame and
ProjectiveGaugeSpan) plus Contact. From the Mathlib checkout, with D an
absolute path to this packet:

    export LEAN_PATH="$D:$LEAN_PATH"
    while read -r m; do
      lake env lean -j1 -M3000 -DwarningAsError=true --root="$D" -o "$D/$m.olean" "$D/$m.lean" || exit 1
    done < "$D/BUILD_ORDER"

The exact raw chart velocity matrix now produces the paper's dual record
section, frame constraint, both actual owner motions and all legal gauge
test equations. The raw block chart has exactly the requested owner kernel.
These are algebraic statements over a field, checked using standard axioms.
No claim of full H3, full incidence, nonlinear dominance or official acceptance.

**Main theorem** `RectangularH3.Projective.raw_localRows_of_NoList`
connects the paper's fixed-output NoList condition directly to
surjectivity of the concrete raw matrix `localRows (actualMatrix ...) none`.
It requires a valid chart, selected basis with the specified evaluations,
a surjective receiving quotient block, and the specified owner columns
realizing the witness; no derivative rank or annihilator hypotheses.
All derivative equations are derived from the concrete family.

Still to do: construct the chart realizing the exact fixed-output data
from (P) (in particular require a surjective F in the generic NoList
construction), transport the output chart to any column, and complete
the subsequent geometric dominance and contact arguments. Reference:
TWENTYFIVE fc29f194675232a073a87817aef5ecbf99bffc40, PROJECTIVE_RECORD
§§2–4; prior Lean packet 644d8c09da6d823ca7cdb823c8e56fe7baea3c4a.
