#!/usr/bin/env bash
set -euo pipefail
root=/tmp/h3-write193
cd "$root"
ij=${1:-0}
d=$(<core-reduced200.path)
for rec in CoreFanPackedMinor200: CoreFanPackedInjective200: CoreFanReducedFormula200:retry; do
  mod=${rec%:*}; tag=${rec#*:}; log="$mod${tag:+.$tag}.log"
  until grep -q '^kernel exit 0 ' "$log" 2>/dev/null &&
      [[ "$mod.olean" -nt "$mod.lean" ]]; do
    if grep -Eq '^(strict|kernel) exit (-[0-9]+|[1-9][0-9]*) ' "$log" 2>/dev/null; then
      echo "$mod failed, downstream left in draft"; exit 1
    fi
    sleep 5
  done
  cp "$mod.olean" "$d/"
done
cd "$d"
mapfile -t wanted < <(jq -r --argjson ij "$ij" '.[] | select(.index==$ij) | (.first[], .leaves[], .final)' PLAN.json)
test "${#wanted[@]}" -gt 0
for mod in "${wanted[@]}"; do
  CHECK_DIR="$PWD" MODULE="$mod" bash "$root/check.sh" > "$mod.log" 2>&1 ||
    { tail -45 "$mod.log"; exit 1; }
  tail -3 "$mod.log"
done
