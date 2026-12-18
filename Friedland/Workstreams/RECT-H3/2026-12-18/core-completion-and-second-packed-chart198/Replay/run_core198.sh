#!/usr/bin/env bash
# Verify sources in dependency order and skip already verified modules.
set -u
cd /tmp/h3-write193
failed=0
for module in CoreFanBaseOnto197 CoreFanSpareBasisProduct197 CoreFanCompletedSpareProducts197 \
   CoreFanAssembleRecord197 CoreFanActualScalarComplete198 CoreFanMatrixOnto198 CoreFanCompletedRecord198 \
   CoreFanOldProductLift198 CoreFanRealSelection198 CoreFanContactMargins198 CoreFanNarrowEight198 \
   CoreFanCriticalInput198 CoreFanActualShape198 CoreFanActualMargins198; do
  (
    flock -w 1100 8 || exit 1
    if [[ -f "$module.olean" && "$module.olean" -nt "$module.lean" ]] &&
      grep -q '^kernel exit 0 ' "$module.log"; then exit 0; fi
    [[ -f "$module.lean" ]] || exit 1
    tmp=$(mktemp ".$module.XXXXXX.log")
    if CHECK_DIR="$PWD" MODULE="$module" bash check.sh > "$tmp" 2>&1; then
      mv "$tmp" "$module.log"
    else
      status=$?
      mv "$tmp" "$module.log"
      tail -25 "$module.log"
      exit "$status"
    fi
  ) 8>".${module}.queue.lock" || failed=1
done
exit "$failed"
