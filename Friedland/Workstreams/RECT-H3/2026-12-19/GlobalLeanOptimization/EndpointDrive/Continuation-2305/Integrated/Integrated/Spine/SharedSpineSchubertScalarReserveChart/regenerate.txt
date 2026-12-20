#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247; R=$B/h3-durable-restart
m=SharedSpineSchubertScalarReserveChart
mapfile -t checked < <(sed -n 's/^#print axioms //p' "$S/$m.lean")
args=()
for p in "${checked[@]}";do args+=(--decl "RectangularH3.SharedSpine.$p");done
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$S/$m.lean" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$S/replay-scalar-reference.sh" --position SharedSpine:exact-target-affine-normal-reference-chart "${args[@]}"
