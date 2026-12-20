#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-higher-0004; R=$B/h3-durable-restart; m=HigherFiniteBlockTransport
export LEAN_PATH="$W/obj:${LEAN_PATH:-}"
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-block-transport-0024.sh" --position HIGHER:fixed-witness-block-common-low-c --decl RectangularH3.LowDeficit.higher_finite_lo_antitone --decl RectangularH3.LowDeficit.higher_affine_test_up
