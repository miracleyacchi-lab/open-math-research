#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-higher-0004; R=$B/h3-durable-restart
m=HigherIndependentNoDiscountRoster
export LEAN_PATH="$W/obj:$B/h3-spine-2247/obj:$R/obj:${LEAN_PATH:-}"
args=()
while IFS= read -r d;do args+=(--decl "RectangularH3.LowDeficit.$d");done < <(sed -n 's/^#print axioms //p' "$W/$m.lean")
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-independent-no-discount.sh" --position HIGHER:actual-no-discount-critical "${args[@]}"
