#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247; R=$B/h3-durable-restart
m=SharedSpinePhysicalScalarBasis
export LEAN_PATH="$S/obj:$B/h3-shared-spine-arithmetic/obj:${LEAN_PATH:-}"
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$S/$m.lean" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$S/replay-scalar-basis-0024.sh" --position SharedSpine:actual-full-kernel --decl RectangularH3.SharedSpine.scalar_physical_full_kernel
