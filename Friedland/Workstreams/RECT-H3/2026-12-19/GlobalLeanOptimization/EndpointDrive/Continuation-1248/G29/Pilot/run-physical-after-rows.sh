#!/bin/bash
set -euo pipefail
d=h3-publish-1248/G29/Pilot
q=h3-g29-rehydrate/left32/next552
m=G29Temporal32At552_01L
for i in $(seq 1 100); do
  if [[ -s "$q/log/$m.accepted" && -s "$q/obj/$m.olean" ]]; then break; fi
  sleep 10
done
src_hash=$(sha256sum "$q/row-split/$m.lean" | cut -d' ' -f1)
grep -Fx "$src_hash strict-independent" "$q/log/$m.accepted"
for m in G29LocalStates552_1248 G29PhysicalStates552_1248 G29WeightedWindow552_1248; do
  bash "$d/run.sh" "$m"
done
