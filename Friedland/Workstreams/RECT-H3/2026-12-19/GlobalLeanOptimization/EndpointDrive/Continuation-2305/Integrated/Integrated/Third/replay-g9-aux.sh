#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart; shift
for m in "$@";do
 args=(); while IFS= read -r n;do args+=(--decl "RectangularH3.ThirdG9.$n");done < <(sed -n 's/^#print axioms //p' "$W/src/$m.lean")
 lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-g9-aux.sh" --position "G9:$m" --input "$W/obj/ThirdG9LiteralStarBudget.olean" "${args[@]}"
done
