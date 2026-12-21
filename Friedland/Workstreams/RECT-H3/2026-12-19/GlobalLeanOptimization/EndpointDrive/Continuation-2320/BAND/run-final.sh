#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace}; cd "$(dirname "$(realpath "$0")")"
# Only run when the cumulative receipt audit includes all 120 required rows.
# replay.sh verifies existing own receipts by SHA instead of executing them again.
for m in BandGroupLower0To81828 BandGroupLower8To241828 BandGroupLower24To381828 BandGroupLower38To481854 BandGroupLower48To601920 BandGroupLower60To721828 BandGroupLower72To881828 BandGroupLower88To1041828 BandGroupLower104To1201828 BandLowerGridComplete1920; do
  bash replay.sh "$B" "$m"
done
