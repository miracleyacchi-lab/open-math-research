#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247; D=$B/h3-shared-spine-arithmetic; R=$B/h3-durable-restart
export LEAN_PATH="$D/obj:$S/obj:${LEAN_PATH:-}"
for m in SharedSpineSchubertRawPairPivot SharedSpineSchubertSimultaneousPullback; do
 args=()
 while IFS= read -r n; do args+=(--decl "RectangularH3.SharedSpine.$n"); done < <(sed -n 's/^#print axioms //p' "$S/$m.lean")
 if [[ $m = SharedSpineSchubertRawPairPivot ]];then args+=(--input "$D/obj/SharedSpinePivotSectionBase.olean");else args+=(--input "$S/obj/SharedSpineSchubertRawPairPivot.olean");fi
 lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$S/$m.lean" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$S/replay-actual-pullback.sh" --position SharedSpine:actual-raw-normal-polynomial-frame --input "$S/replay-actual-pullback.sh" "${args[@]}"
done
