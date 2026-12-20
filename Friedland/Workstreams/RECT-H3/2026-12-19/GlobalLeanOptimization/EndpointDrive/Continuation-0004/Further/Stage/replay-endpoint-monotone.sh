#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-higher-0004; R=$B/h3-durable-restart; m=HigherFiniteEndpointMonotone
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-endpoint-monotone.sh" --position HIGHER:finite-c-endpoint-monotonicity --decl RectangularH3.LowDeficit.higher_finite_denominator_mono
