#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart
m=ThirdG9LiteralStarExtraction
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-literal-star-2348.sh" --position ThirdGap:G9-literal-star-epsilon-transport --decl RectangularH3.ThirdG9.literal_star_difference --decl RectangularH3.ThirdG9.literal_star_ext_at
