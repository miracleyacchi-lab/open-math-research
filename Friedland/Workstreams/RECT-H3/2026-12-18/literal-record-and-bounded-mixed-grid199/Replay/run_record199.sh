#!/usr/bin/env bash
set -euo pipefail
cd /tmp/h3-write193
for prereq in CoreFanCompletedRecord198:final CoreFanOldProductLift198: CoreFanScalarCoordinates199:final CoreFanFiberWithGate199:; do
  mod=${prereq%:*}; suffix=${prereq#*:}; log="$mod${suffix:+.$suffix}.log"
  until grep -q '^kernel exit 0 ' "$log" 2>/dev/null && [[ -f "$mod.olean" && "$mod.olean" -nt "$mod.lean" ]]; do
    if grep -Eq '^(strict|kernel) exit (-[0-9]+|[1-9][0-9]*) ' "$log" 2>/dev/null; then
      printf '%s failed; leaving downstream sources unverified\n' "$mod"
      exit 1
    fi
    sleep 4
  done
done
for mod in CoreFanLiteralRecord199 CoreFanSameBase199; do
  CHECK_DIR=$PWD MODULE="$mod" bash check.sh > "$mod.log" 2>&1
done
