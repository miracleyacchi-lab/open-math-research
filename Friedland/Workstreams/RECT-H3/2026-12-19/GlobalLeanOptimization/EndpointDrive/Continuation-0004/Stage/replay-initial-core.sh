#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-higher-0004; R=$B/h3-durable-restart; m=HigherInitialPureCore
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-initial-core.sh" --position HIGHER:initial-core-kernel --decl RectangularH3.LowDeficit.higher_initial_pure_kernel_iff --decl RectangularH3.LowDeficit.higher_initial_core_surjective
