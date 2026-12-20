#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-third-legacy-exact; R=$B/h3-durable-restart; C=$B/h3-third-geometry-rehydrate
export LEAN_PATH="$W/obj:$C/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
m=ThirdOfficialAfterMatchingPencil
python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-third-pencil.sh" --position ThirdGap:official-H3-Ends-exclude-pencil  --input "$W/obj/ThirdOfficialAfterRestored387Matching.olean" --input "$W/obj/PencilWideGate.olean"  --decl RectangularH3.Backwards107.official_after_387_matching_pencil_ends_next  --decl RectangularH3.Backwards107.third_pencil_24_89_actual_next  --decl RectangularH3.Backwards107.remaining_third_matching_D_next
