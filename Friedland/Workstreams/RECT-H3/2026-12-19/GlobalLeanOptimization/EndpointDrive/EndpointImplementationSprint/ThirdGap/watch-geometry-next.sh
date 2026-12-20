#!/usr/bin/env bash
set -euo pipefail
p=/tmp/h3-third-next
for i in {1..90}; do
 if grep -q 'exit=0' "$p/logs/EarlyCanonicalPurePhysical101.kernel" 2>/dev/null &&
    grep -q 'exit=0' "$p/logs/ThirdGridGeometryGlueNext.kernel" 2>/dev/null; then
  for m in ThirdPacketPlan96Next ThirdPurePlanOfGroupedNext ThirdGridGeometryNext ThirdGridReceiptBridgeNext ThirdActualGridPilotNext ThirdAllocationPacketDispatchNext ThirdFiniteAllocationGridAcceptedBNext; do
   grep -q 'exit=0' "$p/logs/$m.strict" 2>/dev/null && grep -q 'exit=0' "$p/logs/$m.kernel" 2>/dev/null && continue
   bash "$p/resume-stage.sh" replay-four.sh "$m"
  done
  exit 0
 fi
 sleep 24
done
tail -12 "$p/closure-run.log"; exit 1
