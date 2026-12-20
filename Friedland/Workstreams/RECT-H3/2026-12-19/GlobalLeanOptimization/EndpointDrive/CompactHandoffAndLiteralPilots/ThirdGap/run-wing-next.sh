#!/usr/bin/env bash
set -euo pipefail
p=/tmp/h3-third-next
for i in {1..40}; do
  grep -q 'exit=0' "$p/logs/ThirdActualGridPilotNext.kernel" 2>/dev/null && break
  sleep 15
done
grep -q 'exit=0' "$p/logs/ThirdActualGridPilotNext.kernel"
bash "$p/resume-stage.sh" replay-four.sh WingAOP125110 ThirdWingMaskGridNext
for lo in $(seq 9 8 115); do
  hi=$((lo+7)); [[ $hi -gt 115 ]] && hi=115
  bash "$p/resume-stage.sh" replay-four.sh "ThirdWingMaskRows${lo}To${hi}Next"
done
bash "$p/resume-stage.sh" replay-four.sh ThirdWingMaskAllNext
