#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-higher-0004; R=$B/h3-durable-restart; m=HigherFiniteWidth65
export LEAN_PATH="$W/obj:${LEAN_PATH:-}"
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-width-65.sh" --position HIGHER:finite-b65-whole-width --decl RectangularH3.LowDeficit.higher_65_accept_all_active
