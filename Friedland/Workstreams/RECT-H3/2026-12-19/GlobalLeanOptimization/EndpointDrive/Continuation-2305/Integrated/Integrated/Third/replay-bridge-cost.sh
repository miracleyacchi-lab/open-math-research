#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/ThirdG9BridgeCost.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-bridge-cost.sh" --position G9:normalized-bridge-inequalities --decl RectangularH3.ThirdG9.singleton_normalized_bridge_margin --decl RectangularH3.ThirdG9.special_source_large_q_margin
