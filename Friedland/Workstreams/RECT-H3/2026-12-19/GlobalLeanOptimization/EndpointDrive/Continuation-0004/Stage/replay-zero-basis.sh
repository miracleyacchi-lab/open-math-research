#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-higher-0004; R=$B/h3-durable-restart; m=HigherZeroScalarBasis
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-zero-basis.sh" --position HIGHER:t-zero-literal-scalar-basis --decl RectangularH3.LowDeficit.higherZeroScalarBasis --decl RectangularH3.LowDeficit.higher_zero_basis_base --decl RectangularH3.LowDeficit.higher_zero_basis_spare
