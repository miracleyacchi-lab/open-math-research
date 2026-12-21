#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace}; S=$(dirname "$(realpath "$0")"); shift
# Early queue snapshots skipped the physical arm union; ensure exact predecessor
# before compiling the normalization words. Frozen accepted files are untouched.
if [[ "${1:-}" == D8MarkNormWords3761445 && ! -s "$S/log/D8GaleArmFull3761422.accepted" ]]; then
  bash "$S/replay.sh" "$B" D8GaleArmFull3761422
fi
pending=()
for n in "$@"; do
  if [[ -s "$S/log/$n.accepted" ]]; then
    (cd "$S"; sha256sum -c --quiet "log/$n.accepted")
  else
    pending+=("$n")
  fi
done
if (( ${#pending[@]} == 0 )); then exit 0; fi
set -- "${pending[@]}"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="/tmp/h3-case3a-odd-0959/obj:/tmp/h3-case3a-two-0941/obj:$B/h3-third-legacy-exact/obj:/tmp/h3-case3a-divisible-0925/obj:/workspace/scratch/2ad3bf610b58/h3-publish-1312/Diagnostic/PackedBound/obj:/workspace/scratch/2ad3bf610b58/h3-publish-1248/Diagnostic/D8FixedTrace/obj:/tmp/h3-d8-1104/scope-obj:$S/obj:$B/h3-publish-2018/D8Mixed/obj:$B/h3-publish-1920/D8Mixed/obj:$B/h3-publish-1854/D8Mixed/obj:$B/h3-publish-1828/D8Mixed/obj:$B/h3-publish-1759/D8Mixed/obj:$B/h3-publish-1732/D8Mixed/obj:$B/h3-publish-1703/D8Mixed/obj:$B/h3-publish-1624/D8Mixed/obj:$B/h3-publish-1624/D8/obj:$B/h3-publish-1552/Mixed/obj:$B/h3-publish-1522/D8/obj:$B/h3-publish-1522/Arms/obj:$B/h3-publish-1552/D8/obj:$B/h3-publish-1522/Mixed/obj:$B/h3-publish-1422/BAND/Verified/FixedGaleMod:$B/h3-publish-1422/BAND/Verified/GaleGlue:$B/h3-publish-1445/CoordinateCandidate/obj:$B/h3-band-1200/accepted/NormalizedReadback:$B/h3-publish-1422/D8ArmNorm/obj:$B/h3-publish-1422/D8Relation/obj:$B/h3-publish-1422/D8Factor/obj:/tmp/h3-d8-local-1159/obj:/tmp/h3-d8-actual-1139/obj:/tmp/h3-d8-terminal-1116/obj:/tmp/h3-d8-1104/obj:$B/h3-fivecore-poles/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
if [[ -f "$S/CHECKPOINT-CUTOFF" ]] && [[ "$(date +%s)" -ge "$(cat "$S/CHECKPOINT-CUTOFF")" ]]; then exit 4; fi
T0=$(date +%s.%N)
GUARDLOG="$S/log/guard-${1:-none}-$T0.tsv"
guard_release() { printf "%s\t%s\n" released "$(date +%s.%N)" >> "$GUARDLOG"; }
export B S T0 GUARDLOG
export -f guard_release
cd "$B/h3-restored-v4"
QWAIT=135
if [[ -s "$S/CHECKPOINT-CUTOFF" ]]; then
  REM=$(( $(cat "$S/CHECKPOINT-CUTOFF") - $(date +%s) ))
  (( REM > 1 )) || exit 4
  if (( REM <= 135 )); then QWAIT=$(( REM-1 )); fi
fi
lake env flock -E 75 -w "$QWAIT" "$B/h3-recovery-tools/lean.lock" timeout 41 bash -c '
  set -euo pipefail
  cd "$S"
  printf "%s\t%s\n" queued "$T0" > "$GUARDLOG"
  printf "%s\t%s\n" acquired "$(date +%s.%N)" >> "$GUARDLOG"
  trap guard_release EXIT
  if [[ -f "$S/CHECKPOINT-CUTOFF" ]] && [[ "$(date +%s)" -ge "$(cat "$S/CHECKPOINT-CUTOFF")" ]]; then exit 4; fi
  for n in "$@"; do
    if [[ -s log/$n.accepted ]]; then sha256sum -c --quiet "log/$n.accepted"; continue; fi
    awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo > "log/$n.mem"
    test "$(cat "log/$n.mem")" -ge 4450000
    timeout 22 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j1 -M3350 -DwarningAsError=true -o "obj/$n.olean" "$n.lean" > "log/$n.strict" 2>&1
    if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "log/$n.strict"; then exit 1; fi
    timeout 17 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$n" > "log/$n.kernel" 2>&1
    if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "log/$n.kernel"; then exit 1; fi
    sha256sum "$n.lean" "obj/$n.olean" "log/$n.strict" "log/$n.kernel" > "log/$n.accepted"
    cat "log/$n.strict" "log/$n.kernel"
  done
' _ "$@"
