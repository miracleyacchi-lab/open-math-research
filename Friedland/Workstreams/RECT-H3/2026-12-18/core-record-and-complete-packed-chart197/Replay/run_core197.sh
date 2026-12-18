#!/usr/bin/env bash
# Run once after old direct writers finish. Keep independent drafts moving
# even if another cluster fails. Existing validated source is never rerun.
set -u
cd /tmp/h3-write193
failed=0
for module in CoreFanLiteralBasisLift196 CoreFanCapacity197 CoreFanCeilShape197 \
    CoreFanRecordExact197 CoreFanCompleteSlots197 CoreFanSpareBasisProduct197 \
    CoreFanActualScalarKernel197 CoreFanCompletedSpareProducts197; do
  (
    flock -w 1100 8 || exit 1
    if [[ -f "$module.olean" && "$module.olean" -nt "$module.lean" ]] &&
      grep -q '^kernel exit 0 ' "$module.log"; then exit 0; fi
    if [[ ! -f "$module.lean" ]]; then exit 1; fi
    tmp=$(mktemp ".$module.XXXXXX.log")
    if CHECK_DIR="$PWD" MODULE="$module" bash check.sh > "$tmp" 2>&1; then
      mv "$tmp" "$module.log"
    else
      status=$?
      mv "$tmp" "$module.log"
      tail -30 "$module.log"
      exit "$status"
    fi
  ) 8>".${module}.queue.lock" || failed=1
done
exit "$failed"
