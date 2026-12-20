#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-sixone-eta-overlay; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj; T=$B/h3-third-legacy-exact/obj
export LEAN_PATH="$W/obj:$O:$T:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$LEAN_PATH"
m=OfficialAfterSpareSixOne
python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed"  --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-official-after-spare-sixone.sh"  --position FirstAxes:official-scope-after-SIX-ONE --decl RectangularH3.Backwards107.official_after_spare_and_six_one_ends  --input "$T/ThirdOfficialAfterPencilSpare.olean" --input "$W/obj/SixOneActualCriticalGrid.olean"  --input "$W/obj/SixOneOddBudgetD1.olean" --input "$W/obj/SixOneD1Balanced.olean"
