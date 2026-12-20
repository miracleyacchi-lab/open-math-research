#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-third-legacy-exact; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj; C=$B/h3-third-geometry-rehydrate
export LEAN_PATH="$W/obj:$C/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$O:$LEAN_PATH"
m=OfficialAfterSixOne
python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-official-sixone.sh" --position FirstAxes:official-H3-Ends-exclude-six-one  --input "$W/obj/ThirdOfficialAfterMatchingPencil.olean" --input "$O/SixOneActualCriticalGrid.olean"  --decl RectangularH3.Backwards107.sixOneActualHit_valid  --decl RectangularH3.Backwards107.official_after_387_matching_pencil_six_one_ends
