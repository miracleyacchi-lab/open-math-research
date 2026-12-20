#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247; R=$B/h3-durable-restart
m=SharedSpinePhysicalScalarRadials
export LEAN_PATH="$S/obj:$B/h3-shared-spine-arithmetic/obj:${LEAN_PATH:-}"
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$S/$m.lean" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$S/replay-scalar-physical-0004.sh" --position SharedSpine:literal-scalar-radial-kernel --decl RectangularH3.SharedSpine.scalar_physical_radial_coordinate --decl RectangularH3.SharedSpine.scalar_physical_radials_independent --decl RectangularH3.SharedSpine.scalar_physical_radial_in_kernel
