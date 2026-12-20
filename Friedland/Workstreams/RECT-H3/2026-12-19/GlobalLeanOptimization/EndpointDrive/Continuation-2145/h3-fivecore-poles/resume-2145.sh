#!/usr/bin/env bash
# Run from the pinned project via lake env; do not start a parallel copy.
set -euo pipefail
B=$1; W=$B/h3-fivecore-poles
case ${2:-} in
  fivecore) bash "$W/verify.sh" "$B" FiveCore_sameBpPackedSplit \
     FiveCore_diffBpBpPackedChunk24 FiveCore_diffBpBpPackedSplit FiveCoreOriginalChecks ;;
  poles-radial)
     mapfile -t order < <(tr ' ' '\n' < "$W/logs/POLES-RADIAL-SPLIT.order")
     bash "$W/verify.sh" "$B" "${order[@]}" PolesPackedRadialOffset ;;
  third-official)
     test -s "$B/h3-third-legacy-exact/wide-analytic-obj/EarlyThirdAnalyticGrid100.olean"
     exec bash "$B/h3-sixone-eta-overlay/replay-official-after-third-wide-non-four.sh" "$B" ;;
  *) echo 'second argument: fivecore, poles-radial, or third-official' >&2; exit 2 ;;
esac
