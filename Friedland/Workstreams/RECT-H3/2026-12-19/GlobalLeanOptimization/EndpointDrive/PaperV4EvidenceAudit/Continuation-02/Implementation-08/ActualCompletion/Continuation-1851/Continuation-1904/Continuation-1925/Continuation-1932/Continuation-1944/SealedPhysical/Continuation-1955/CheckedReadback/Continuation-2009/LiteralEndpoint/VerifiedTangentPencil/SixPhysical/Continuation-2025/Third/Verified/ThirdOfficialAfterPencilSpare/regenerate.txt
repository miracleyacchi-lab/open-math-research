#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-third-legacy-exact; R=$B/h3-durable-restart; C=$B/h3-third-geometry-rehydrate
export LEAN_PATH="$W/obj:$C/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
m=ThirdOfficialAfterPencilSpare
python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-third-spare.sh" --position ThirdGap:official-H3-Ends-exclude-spare-owner  --input "$W/obj/ThirdOfficialAfterMatchingPencil.olean" --input "$W/obj/MidSpareCritical.olean"  --decl RectangularH3.Backwards107.thirdSpareOwnerValid_next  --decl RectangularH3.Backwards107.official_after_pencil_and_spare_owner_next
