#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-sixone-eta-overlay; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj; T=$B/h3-third-legacy-exact/obj
export LEAN_PATH="$W/obj:$O:$T:$B/h3-third-geometry-rehydrate/obj:$B/h3-g29-rehydrate/obj:$LEAN_PATH"
unit() {
  local m=$1 decl=$2; shift 2
  python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed"     --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-eta-routes.sh"     --position "FIRSTAXES:exact-narrow-route:$m" --decl "RectangularH3.Backwards107.$decl" \
    "$@" > "$W/$m.log" 2>&1
}
unit PaperRowsLiteralInterface126 PaperRows --input "$T/Plateau.olean"
unit PaperRowsAfterSixOne paperRows_of_withoutSixOne --input "$W/obj/PaperRowsLiteralInterface126.olean"   --input "$W/obj/SixOneActualCriticalGrid.olean" --input "$W/obj/SixOneOddBudgetD1.olean" --input "$W/obj/SixOneD1Balanced.olean"
unit OfficialAfterSpareSixOne official_after_spare_and_six_one_ends --input "$T/ThirdOfficialAfterPencilSpare.olean"   --input "$W/obj/SixOneActualCriticalGrid.olean" --input "$W/obj/SixOneOddBudgetD1.olean" --input "$W/obj/SixOneD1Balanced.olean"
