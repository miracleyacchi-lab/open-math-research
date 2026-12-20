#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-spine-2247
bash "$W/replay-staged-fixedp-2348.sh" "$B" SharedSpineFixedPAffineFreeze SharedSpineFixedPCoordinateReadback SharedSpineFixedPShiftLengths SharedSpineFixedPDirectnessReindex SharedSpineFixedPActualShiftReference
for n in $(seq 1 220); do
  if [[ -s "$W/obj/SharedSpineFixedPCenterFrames.olean" && -s "$W/obj/SharedSpineFixedPNumeratorDescent.olean" ]]; then break; fi
  sleep 2
done
[[ -s "$W/obj/SharedSpineFixedPCenterFrames.olean" && -s "$W/obj/SharedSpineFixedPNumeratorDescent.olean" ]]
bash "$W/replay-staged-fixedp-2348.sh" "$B" SharedSpineFixedPAffineAfterShift
