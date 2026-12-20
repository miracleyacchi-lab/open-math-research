#!/usr/bin/env bash
set -euo pipefail
BASE=$1; D=$BASE/h3-next-physical/FIRSTAXES; B=$BASE/h3-band-rehydrate; R=$BASE/h3-durable-restart
mkdir -p "$D/pinned/log"
export LEAN_PATH="$B/obj:$LEAN_PATH"
for m in SixOnePivotChart140 SixOnePivotCofactor140 SixOneCommonCandidate140 SixOneCommonSurj140 SixOneClusterCommonLift141 SixOneEpsLift145 SixOneGenuineArms142 SixOneActualGrid143 SixOneReceiverToGrid145; do
  [ ! -s "$B/obj/$m.olean" ] || continue
  (
    flock 9
    while [ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -lt 4450000 ]; do sleep 5; done
    cd "$D/pinned"
    timeout 140 lean -j1 -M3350 -o "$B/obj/$m.olean" "$m.lean"
  ) 9>"$BASE/h3-recovery-tools/lean.lock" > "$D/pinned/log/$m.restore.log" 2>&1
  printf '%s restore-only\n' "$m"
done
python3 "$R/replay_unit.py" --project "$PWD" --source "$D/SixOneActualOwnedB143.lean" --objects "$B/obj" --store "$R/sealed" --lock "$BASE/h3-recovery-tools/lean.lock" --recipe "$D/pinned/SOURCE-PINS.tsv" --input "$D/pinned/SixOneGenuineArms142.lean" --input "$B/obj/SixOneGenuineArms142.olean" --position FIRSTAXES:howner:Barm --decl RectangularH3.FirstAxes.SixOne.actualOwnedBColumns_tangent143 --decl RectangularH3.FirstAxes.SixOne.actualOwnedBColumns_recover143
