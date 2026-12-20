#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-higher-0004; R=$B/h3-durable-restart; m=HigherFiniteRouteBlocks
export LEAN_PATH="$W/obj:${LEAN_PATH:-}"
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-route-blocks-0024.sh" --position HIGHER:exact-refined-f-intervals --decl RectangularH3.LowDeficit.higher_refined_small_f_interval --decl RectangularH3.LowDeficit.higher_refined_large_f_interval
