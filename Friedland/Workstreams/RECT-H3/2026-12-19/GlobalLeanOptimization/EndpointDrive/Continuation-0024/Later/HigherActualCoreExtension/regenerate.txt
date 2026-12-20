#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-higher-0004; R=$B/h3-durable-restart; m=HigherActualCoreExtension
export LEAN_PATH="$W/obj:${LEAN_PATH:-}"
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-actual-extension.sh" --position HIGHER:actual-core-extensions --decl RectangularH3.LowDeficit.higher_extend_actual_projection --decl RectangularH3.LowDeficit.higher_initial_actual_core
