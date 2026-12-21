#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace}; S=$(dirname "$(realpath "$0")"); shift
# This tranche adopted compressed same-mark receipts at the next untouched mark.
if [[ -f "$S/SWITCH-AFTER-3" && $# -ge 1 && "$1" == D8ArmData41552 ]]; then
  exit 4
fi
# Fast exit for an already frozen one-module request (no lock spent on it).
if [[ $# -eq 1 && -s "$S/log/$1.accepted" ]]; then
  (cd "$S"; sha256sum -c --quiet "log/$1.accepted")
  exit
fi
# Only the small bounded follow-on groups. Each retains individual strict/K
# caps, while the whole lock section remains capped at 41 seconds.
if [[ $# -eq 1 && -f "$S/BATCH-SMALL-CHAIN" ]]; then
  if [[ "$1" == D8ArmFiberY1552 ]]; then
    set -- "$1" D8ArmPhysical1552
  elif [[ "$1" == D8ArmData11552 ]]; then
    set -- "$1" D8Arm1Rows0to71552 D8Arm1Rows7to141552 D8Arm1Rows14to211552
  elif [[ "$1" == D8Arm1Rows21to281552 ]]; then
    set -- "$1" D8Arm1Rows28to351552 D8Arm1Rows35to421552 D8Arm1Rows42to491552
  elif [[ "$1" =~ ^D8ArmData([0-9]+)1552$ ]]; then
    set -- "$1" "D8Arm${BASH_REMATCH[1]}Rows0to71552"
  elif [[ "$1" =~ ^D8Arm([0-9]+)Rows7to141552$ ]]; then
    set -- "$1" "D8Arm${BASH_REMATCH[1]}Rows14to211552"
  elif [[ "$1" =~ ^D8Arm([0-9]+)Rows21to281552$ ]]; then
    set -- "$1" "D8Arm${BASH_REMATCH[1]}Rows28to351552"
  elif [[ "$1" =~ ^D8Arm([0-9]+)Rows35to421552$ ]]; then
    set -- "$1" "D8Arm${BASH_REMATCH[1]}Rows42to491552"
  elif [[ "$1" =~ ^D8ArmAll([0-9]+)1552$ ]]; then
    set -- "$1" "D8ArmDone${BASH_REMATCH[1]}1552"
  fi
fi
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="/tmp/h3-case3a-odd-0959/obj:/tmp/h3-case3a-two-0941/obj:$B/h3-third-legacy-exact/obj:/tmp/h3-case3a-divisible-0925/obj:/workspace/scratch/2ad3bf610b58/h3-publish-1312/Diagnostic/PackedBound/obj:/workspace/scratch/2ad3bf610b58/h3-publish-1248/Diagnostic/D8FixedTrace/obj:/tmp/h3-d8-1104/scope-obj:$S/obj:$B/h3-publish-2123/PaperD8/obj:$B/h3-publish-2018/Representative/obj:$B/h3-publish-2018/PaperD8/obj:$B/h3-publish-1920/PaperD8/obj:$B/h3-publish-1854/D8/obj:$B/h3-publish-1828/D8/obj:$B/h3-publish-1759/D8/obj:$B/h3-publish-1732/D8/obj:$B/h3-publish-1703/D8/obj:$B/h3-publish-1624/D8/obj:$B/h3-publish-1552/D8/obj:$B/h3-publish-1522/D8/obj:$B/h3-publish-1522/Arms/obj:$B/h3-publish-1445/CoordinateCandidate/obj:$B/h3-band-1200/accepted/NormalizedReadback:$B/h3-publish-1422/D8ArmNorm/obj:$B/h3-publish-1422/D8Relation/obj:$B/h3-publish-1422/D8Factor/obj:/tmp/h3-d8-local-1159/obj:/tmp/h3-d8-actual-1139/obj:/tmp/h3-d8-terminal-1116/obj:/tmp/h3-d8-1104/obj:$B/h3-fivecore-poles/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$B/h3-publish-1522/Mixed/obj:$B/h3-publish-1445/CoordinateCandidate/obj:$B/h3-publish-1422/BAND/Verified/FixedGaleMod:$B/h3-publish-1552/BAND/obj:$B/h3-publish-1522/BAND/obj:$B/h3-publish-1522/Arms/obj"
QSTART=$(date +%s.%N)
QFILE="$S/log/guard-$1-$QSTART.tsv"
printf 'queued\t%s\t%s\n' "$QSTART" "$*" > "$QFILE"
export B S QFILE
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
  printf "entered\t%s\n" "$(date +%s.%N)" >> "$QFILE"
  finish_q() { printf "left\t%s\n" "$(date +%s.%N)" >> "$QFILE"; }
  trap finish_q EXIT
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
