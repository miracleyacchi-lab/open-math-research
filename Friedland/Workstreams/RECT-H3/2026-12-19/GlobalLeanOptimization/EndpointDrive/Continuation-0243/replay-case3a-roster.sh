#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}"); shift
export LEAN_PATH="$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:${LEAN_PATH:-}"
S=$B/h3-spine-2247
if [[ ! -s "$S/obj/SharedSpineActualFixedPShiftCounted.olean" ]]; then
  echo "independently replay the fixedp-plan first";exit 2
fi
bash "$B/h3-publish-0243/replay-case3a-0243.sh" "$B" SharedSpineHalfKLabelRoster SharedSpineActualCase3aHalfwidthQReference
