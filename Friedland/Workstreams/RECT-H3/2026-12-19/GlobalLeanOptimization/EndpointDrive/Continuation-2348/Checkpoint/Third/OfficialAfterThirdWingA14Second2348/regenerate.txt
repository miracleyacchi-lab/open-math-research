#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart; T=$B/h3-third-legacy-exact
export LEAN_PATH="$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
export LEAN_PATH="$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
m=OfficialAfterThirdWingA14Second2348
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-wing-a14-second.sh" --position ThirdGap:wing-A14-contiguous-58-to-64-root  --decl RectangularH3.Backwards107.valid_third_wing_a14_second_2348  --decl RectangularH3.Backwards107.official_after_third_wing_a14_second_ends_2348  --input "$W/obj/OfficialAfterThirdWingA14First2329.olean" --input "$W/obj/ThirdWingThinA14Part02.olean" --input "$W/obj/ThirdWingThinA14Part03.olean" --input "$W/obj/ThirdWingThinA14Part04.olean"
