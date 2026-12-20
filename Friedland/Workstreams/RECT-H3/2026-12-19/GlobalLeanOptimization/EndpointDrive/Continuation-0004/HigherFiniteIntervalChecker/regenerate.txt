#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-higher-0004; R=$B/h3-durable-restart; m=HigherFiniteIntervalChecker
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-finite-65.sh" --position HIGHER:finite-b65-scalar-slice --decl RectangularH3.LowDeficit.higher_candidate_of_accept --decl RectangularH3.LowDeficit.higher_65_accept_9_12
