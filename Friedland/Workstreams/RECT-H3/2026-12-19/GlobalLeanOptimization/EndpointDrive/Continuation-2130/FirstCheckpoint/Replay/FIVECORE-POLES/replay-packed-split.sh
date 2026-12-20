#!/usr/bin/env bash
set -euo pipefail
B=$1; shift; W=$B/h3-fivecore-poles
for m in "$@"; do
  if [ -s "$W/logs/$m.accepted" ]; then continue; fi
  mapfile -t order < "$W/logs/${m}Split.order"
  bash "$W/verify.sh" "$B" "${order[@]}"
done
