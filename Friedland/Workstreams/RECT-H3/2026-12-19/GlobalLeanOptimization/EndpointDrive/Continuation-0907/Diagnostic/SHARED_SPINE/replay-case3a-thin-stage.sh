#!/usr/bin/env bash
set -euo pipefail
# Thin diagnostic only; not the ordinary source frontend.
# Usage: bash replay-case3a-thin-stage.sh WORKSPACE {local|root}
B=$(realpath "${1:?workspace root}")
W=$(cd "$(dirname "$0")" && pwd)
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$W/obj:$B/h3-g9-third-exact/obj:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
cd "$B/h3-restored-v4"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd "$W"
mkdir -p obj
stage=${2:?choose local or root}
test "$stage" != root || test -s obj/Case3aLocalStandard0848.olean
logs=$(mktemp -d "$W/thin-stage.XXXXXX")
echo "Logs: $logs"
for stage in "$stage"; do
  case "$stage" in
    local) module=Case3aLocalStandard0848 ;;
    root) module=OfficialCase3aHigh0848 ;;
    *) echo "Unknown stage: $stage" >&2; exit 2 ;;
  esac
  set +e
  flock -E 73 -w "${H3_LOCK_WAIT:-120}" "$B/h3-recovery-tools/lean.lock" bash -c '
    set -euo pipefail
    awk '\''/^MemAvailable:/ {exit $2<4450000?1:0}'\'' /proc/meminfo || exit 75
    python3 "$3" timeout -k 5 80 \
      lean -j1 -M3350 -DwarningAsError=true --run Case3aThinReplay.lean "$1"
    python3 "$3" timeout -k 5 80 leanchecker -v "$2"
  ' guard "$stage" "$module" "$B/h3-g9-third-exact/run-process-metrics.py" 2>&1 | tee "$logs/$module.log"
  rc=${PIPESTATUS[0]}
  set -e
  if [[ $rc == 73 ]]; then echo "Lock unavailable; no Lean process launched." | tee -a "$logs/$module.log"; fi
  exit "$rc"
done
