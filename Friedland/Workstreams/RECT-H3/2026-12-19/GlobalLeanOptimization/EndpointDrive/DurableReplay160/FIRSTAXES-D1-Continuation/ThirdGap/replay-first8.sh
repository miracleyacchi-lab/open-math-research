#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "$1"); C="$B/h3-third-geometry-rehydrate"; D="$B/h3-next-physical/ThirdGap"; R="$B/h3-durable-restart"
export LEAN_PATH="$C/obj:$R/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
for tick in $(seq 1 120); do
  if [ -s "$C/obj/ThirdAllocationPacketDispatchNext.olean" ]; then break; fi
  sleep 10
done
test -s "$C/obj/ThirdAllocationPacketDispatchNext.olean"
a=(--decl RectangularH3.EarlyTransport46.third_actual_17_78_85)
for i in $(seq 78 85); do a+=(--decl "RectangularH3.EarlyTransport46.grid_gap3_17_${i}_archived"); done
python3 "$R/replay_unit.py" --project "$PWD" --source "$D/ThirdGridFirst8Actual.lean" --objects "$C/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$D/first8-recipe.txt" --input "$R/ThirdGap160/ThirdAllocA17B0.lean" --input "$R/obj/ThirdAllocA17B0.olean" --input "$C/ThirdAllocationPacketDispatchNext.lean" --input "$C/obj/ThirdAllocationPacketDispatchNext.olean" --input "$C/GEOMETRY-SHA256.tsv" --position THIRD:17:78-85:actual-GridSpan "${a[@]}"
