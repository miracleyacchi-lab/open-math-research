#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247; R=$B/h3-durable-restart
m=SharedSpinePhysicalRadialRoster
export LEAN_PATH="$S/obj:$B/h3-shared-spine-arithmetic/obj:${LEAN_PATH:-}"
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$S/$m.lean" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$S/replay-scalar-roster-0024.sh" --position SharedSpine:actual-radial-roster --decl RectangularH3.SharedSpine.scalar_physical_roster
