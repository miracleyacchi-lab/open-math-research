#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}"); M=${2:?Lean module}
D=$(cd "$(dirname "$0")" && pwd)
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$D/obj:$B/h3-g29-rehydrate/obj"
cd "$B/h3-restored-v4"
args=()
while read -r decl; do args+=(--decl "RectangularH3.Krylov.Small01LeftPolyTapes.$decl"); done < <(awk '/^#print axioms/{print $3}' "$D/$M.lean")
for e in $(awk '/^import/{print $2}' "$D/$M.lean"); do
  for o in "$D/obj" "$B/h3-g29-rehydrate/obj"; do
    if [[ -s "$o/$e.olean" ]]; then args+=(--input "$o/$e.olean"); break; fi
  done
done
python3 "$B/h3-g9-third-exact/run-process-metrics.py" lake env python3 "$B/h3-durable-restart/replay_unit.py" \
 --project "$PWD" --source "$D/$M.lean" --objects "$D/obj" --store "$B/h3-durable-restart/sealed" \
 --lock "$B/h3-recovery-tools/lean.lock" --recipe "$D/replay-tail.sh" --timeout 45 \
 --position G29:Left:Padé-polynomial-consumer "${args[@]}"
