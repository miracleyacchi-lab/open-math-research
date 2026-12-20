#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-higher-2348; S=$B/h3-durable-restart; m=HigherScalarBoundary
lake env python3 "$S/replay_unit.py" --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$S/sealed" --lock "$B/h3-recovery-tools/lean.lock" --position HIGHER:corrected-scalar-boundaries --recipe "$W/replay-scalar.sh" --decl RectangularH3.HigherScalarBoundary.one_large_contact --decl RectangularH3.HigherScalarBoundary.one_actual_U_lt_one --decl RectangularH3.HigherScalarBoundary.nine_lower --decl RectangularH3.HigherScalarBoundary.nine_large_contact --decl RectangularH3.HigherScalarBoundary.nine_threshold_from_U
