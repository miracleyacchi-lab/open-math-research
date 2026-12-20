#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-sixone-eta-overlay; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj; T=$B/h3-third-legacy-exact/obj
export LEAN_PATH="$W/obj:$O:$T:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$LEAN_PATH"
m=OfficialAfterG9Pure
python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed"  --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-official-after-g9-pure.sh"  --position ThirdGap:official-scope-after-G9-pure --decl RectangularH3.Backwards107.official_after_spare_six_one_and_g9_pure_ends  --input "$T/ThirdG9PureActualNext.olean" --input "$W/obj/OfficialAfterSpareSixOne.olean"
