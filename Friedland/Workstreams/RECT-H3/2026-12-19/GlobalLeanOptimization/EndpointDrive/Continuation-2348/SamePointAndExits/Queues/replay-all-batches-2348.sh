#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-spine-2247
for n in $(seq 1 180); do
  [[ ! -s "$W/obj/SharedSpineFixedPSectionEvaluation.olean" ]] || break
  sleep 2
done
[[ -s "$W/obj/SharedSpineFixedPSectionEvaluation.olean" ]]
bash "$W/replay-staged-fixedp-2348.sh" "$B" SharedSpineFixedPSectionGuard SharedSpineFixedPAffineAllBatches SharedSpineFixedPNumeratorDescent
