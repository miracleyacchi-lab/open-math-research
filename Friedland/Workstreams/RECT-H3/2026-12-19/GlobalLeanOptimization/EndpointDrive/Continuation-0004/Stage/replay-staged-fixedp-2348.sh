#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247; R=$B/h3-durable-restart
export LEAN_PATH="$S/obj:$B/h3-shared-spine-arithmetic/obj:${LEAN_PATH:-}"
for m in "${@:2}"; do
  args=()
  while IFS= read -r d; do args+=(--decl "RectangularH3.SharedSpine.$d"); done < <(sed -n 's/^#print axioms //p' "$S/$m.lean")
  r=$(sha256sum "$S/$m.lean" | cut -d' ' -f1)
  if [[ -s "$R/sealed/$m-$r/receipt.json" ]]; then continue; fi
  lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$S/$m.lean" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$S/replay-staged-fixedp-2348.sh" --position SharedSpine:fixed-P:fixed-raw-sources "${args[@]}"
done
