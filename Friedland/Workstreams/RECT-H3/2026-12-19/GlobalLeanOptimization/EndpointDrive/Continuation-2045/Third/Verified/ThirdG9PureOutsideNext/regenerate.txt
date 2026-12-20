#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-third-legacy-exact; R=$B/h3-durable-restart
export LEAN_PATH="$W/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
m=ThirdG9PureOutsideNext
python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-g9-pure-outside.sh" --position ThirdGap:G9-actual-13-90-91 --decl RectangularH3.Backwards107.g9_13_90_outside_four_screens_next --decl RectangularH3.Backwards107.g9_13_91_outside_four_screens_next
