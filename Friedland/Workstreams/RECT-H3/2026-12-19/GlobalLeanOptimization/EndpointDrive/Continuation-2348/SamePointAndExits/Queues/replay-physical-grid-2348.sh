#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart
m=ThirdG9PhysicalGridTransport
export LEAN_PATH="$B/h3-third-legacy-exact/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-physical-grid-2348.sh" --position ThirdGap:G9-special-fibre-to-actual-GridSpan --decl RectangularH3.ThirdG9.grid_of_literal_star_specialization_next
