#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart; T=$B/h3-third-legacy-exact
export LEAN_PATH="$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
export LEAN_PATH="$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
m=OfficialAfterThirdWingA15Second0004
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-wing-a15-second-0004.sh" --position ThirdGap:wing-A15-46-to-54-root  --decl RectangularH3.Backwards107.valid_third_wing_a15_second_0004  --decl RectangularH3.Backwards107.official_after_third_wing_a15_second_ends_0004  --input "$W/obj/OfficialAfterThirdWingA15First0004.olean" --input "$W/obj/ThirdWingThinA15Part02.olean" --input "$W/obj/ThirdWingThinA15Part03.olean" --input "$W/obj/ThirdWingThinA15Part04.olean"
