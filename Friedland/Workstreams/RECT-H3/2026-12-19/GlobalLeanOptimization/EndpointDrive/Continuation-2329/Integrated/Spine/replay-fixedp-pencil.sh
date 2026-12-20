#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247; D=$B/h3-shared-spine-arithmetic; R=$B/h3-durable-restart
m=SharedSpineFixedPActualPencil
export LEAN_PATH="$S/obj:$D/obj:${LEAN_PATH:-}"
args=(); while IFS= read -r n; do args+=(--decl "RectangularH3.SharedSpine.$n"); done < <(sed -n 's/^#print axioms //p' "$S/$m.lean")
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$S/$m.lean" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$S/replay-fixedp-pencil.sh" --position SharedSpine:original-pencils-with-entire-annihilator "${args[@]}"
