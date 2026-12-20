#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247; D=$B/h3-shared-spine-arithmetic; R=$B/h3-durable-restart
export LEAN_PATH="$D/obj:$S/obj:${LEAN_PATH:-}"
m=SharedSpineSchubertRawPairRankGuard
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$S/$m.lean" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$S/replay-raw-rank.sh" --position SharedSpine:literal-raw-rank-guard --input "$S/obj/SharedSpineSchubertRawPairPivot.olean" --decl RectangularH3.SharedSpine.rawPairNormalConstraint_rank_le
