#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart
m=ThirdG9G2ActualFourChart
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-g2-four-chart-0115.sh" --position ThirdGap:G2-four-literal-rows --decl RectangularH3.ThirdG9.g2_actual_four_values
