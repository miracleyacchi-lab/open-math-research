#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart
m=ThirdG8SlopeArithmetic
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-g8-slope.sh" --position ThirdGap:G8-exact-nonflat-donor-loss-monotonicity --decl RectangularH3.ThirdG9.g8_nonflat_compare
