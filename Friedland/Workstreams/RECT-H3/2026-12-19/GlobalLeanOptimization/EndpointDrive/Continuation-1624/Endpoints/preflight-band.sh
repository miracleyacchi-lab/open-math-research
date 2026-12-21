#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace}")
S=$(dirname "$(realpath "$0")")
n=BandOfficialImportPreflight1624
cd "$B/h3-restored-v4"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
ACTIVE=/tmp/h3-case3a-d7-official-1104-MiZuhZ/ACTIVE-LEAN-PATH
prefix="$S/obj:$B/h3-publish-1552/Endpoints/obj:$(cat "$ACTIVE")"
# Append only; in particular the latest root's SixOne pins keep priority.
extra="$B/h3-publish-1552/BAND/obj:$B/h3-publish-1522/Arms/obj:$B/h3-publish-1522/BAND/obj:$B/h3-publish-1445/CoordinateCandidate/obj:$B/h3-publish-1522/Mixed/obj:$B/h3-band-1200/accepted/NormalizedReadback:$B/h3-publish-1422/D8ArmNorm/obj:$B/h3-publish-1422/D8Relation/obj:$B/h3-publish-1422/D8Factor/obj:/tmp/h3-d8-local-1159/obj:/tmp/h3-d8-actual-1139/obj:/tmp/h3-d8-terminal-1116/obj:/tmp/h3-d8-1104/obj:$B/h3-fivecore-poles/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
export LEAN_PATH="$prefix:$extra"
export B S n
lake env bash -c '
  set -euo pipefail
  cd "$S"
  exec 9<"$B/h3-recovery-tools/lean.lock"
  start=$(date +%s%N)
  flock -E 75 -w 135 -x 9
  echo "$(( $(date +%s%N)-start ))" >"log/$n.lock-wait-ns"
  test "$(awk "/^MemAvailable:/{print \$2}" /proc/meminfo)" -ge 4450000
  timeout 22 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j1 -M3350 -DwarningAsError=true "$n.lean" >"log/$n.strict" 2>&1 || { cat "log/$n.strict"; exit 1; }
  cat "log/$n.strict"
'
