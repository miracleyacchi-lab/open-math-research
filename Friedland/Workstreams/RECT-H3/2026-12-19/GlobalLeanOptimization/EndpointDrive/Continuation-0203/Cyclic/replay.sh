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
# Receiver-zero physical completion is on the actual critical path.
# Wait outside flock for these later generic consumers, never bypass the guard.
if [[ -s "$S/WAIT-FOR-G29-ZERO" && $# -ge 1 && "$1" =~ ^CyclicAll(LocalOrdinary|LocalTail|Package|LocalPackageMap)0134$ ]]; then
  while [[ ! -s "$B/h3-publish-0134/G29/log/G29OneTargetZeroProjected.accepted" ]]; do
    (( $(date +%s) < $(cat "$S/CHECKPOINT-CUTOFF") )) || exit 4
    sleep 2
  done
fi
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$S/obj:$B/h3-publish-0134/Cyclic/obj:$B/h3-publish-0203/G29/obj:$B/h3-publish-0134/G29/obj:$B/h3-publish-0113/Cyclic/obj:$B/h3-publish-0113/G29/obj:$B/h3-publish-2320/G29/obj:$B/h3-publish-0027/Cyclic/obj:$B/h3-publish-0027/G29/obj:$B/h3-publish-0005/Cyclic/obj:$B/h3-publish-0005/G29/obj:$B/h3-publish-2342/Cyclic/obj:$B/h3-publish-2342/G29/obj:$B/h3-publish-2320/Cyclic/obj:$B/h3-publish-2258/Cyclic/obj:$B/h3-publish-2258/G29/obj:$B/h3-band-rehydrate/obj:$B/h3-fivecore-poles/obj:$B/h3-d8-official-prep-2232/merged-k-regular"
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
