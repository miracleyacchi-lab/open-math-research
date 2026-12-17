#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
# Configure the same Lean/mathlib toolchain and archived import paths.
: "${RESEARCH_LEAN_PATH:?colon-separated archived and mathlib object roots}"
: "${LEAN_LOCK:?the same shared verification lock used by all jobs}"
export LEAN_PATH="$PWD:$RESEARCH_LEAN_PATH"
for m in "$@"; do
  (
    flock -w 2400 9 || exit 84
    test "$(awk '/MemAvailable:/{print $2}' /proc/meminfo)" -ge 4450000 || exit 85
    python3 stats.py "$m"
  ) 9<"$LEAN_LOCK"
done
