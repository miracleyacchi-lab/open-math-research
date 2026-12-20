#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-higher-2348; S=$B/h3-durable-restart; m=HigherReserveActualSlots
lake env python3 "$S/replay_unit.py" --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$S/sealed" --lock "$B/h3-recovery-tools/lean.lock" --position HIGHER:per-row-reserve-slots --recipe "$W/replay.sh" --decl RectangularH3.LowDeficit.higher_extra_products_fit --decl RectangularH3.LowDeficit.higherExtraRowSlot --decl RectangularH3.LowDeficit.higherWidthSlots
