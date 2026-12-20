#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-spine-2247
bash "$W/replay-staged-fixedp-2348.sh" "$B" SharedSpineAffineNormalReadback SharedSpineFixedPEntireNormal SharedSpineAffinePrimalReadback SharedSpineNormalScalarCrossGuard SharedSpineNormalAffineSchubertH3
for n in $(seq 1 250); do
  [[ ! -s "$W/obj/SharedSpineFixedPAffineAfterShift.olean" ]] || break
  sleep 2
done
test -s "$W/obj/SharedSpineFixedPAffineAfterShift.olean"
bash "$W/replay-staged-fixedp-2348.sh" "$B" SharedSpineFixedPShiftMatrixReference SharedSpineFixedPAffineOriginal SharedSpineNormalAffineGenuineSchubert
