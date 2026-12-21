#!/bin/bash
set -euo pipefail
G29_PACK_LOCKED=0
if [[ "$#" == 3 && "$1" == group ]]; then G29_PACK_LOCKED=1; fi
dst=$(cd "$(dirname "$0")" && pwd)
old=$(cd "$dst/../.." && pwd)
root=$(dirname "$old")
tools="$root/h3-recovery-tools"
export PATH="$tools/lean-4.33.1-linux/bin:$PATH"
export G29_NEXT="$dst"
timeout_flags=()
if [[ "$G29_PACK_LOCKED" == 1 ]]; then timeout_flags+=(--foreground); fi
if [[ "$#" == 0 ]]; then
  exec 7<"$old/left32-continuation.lock"
  flock -n 7 || { echo 'existing G29 continuation worker; no duplicate'; exit 75; }
fi
if [[ ! -s "$dst/generation.log" ]]; then
  python -B "$dst/emit_next520.py" | tee "$dst/generation.log"
  (cd "$dst"; sha256sum G29*.lean row-split/*.lean > SOURCE-SHA256)
fi
cd "$root/h3-restored-v4"
export LEAN_PATH="$dst/obj:$old/left32/next488/obj:$old/left32/next456/obj:$old/left32/next424/obj:$old/left32/next392/obj:$old/left32/next360/obj:$old/left32/next328/obj:$old/left32/next296/obj:$old/left32/next264/obj:$old/left32/next232/obj:$old/obj:$(lake env printenv LEAN_PATH)"
ver=$(lean --version)
echo "toolchain=$ver"; [[ "$ver" == *4.33.1* ]]
run() (
  m="$1"; src="$2/$m.lean"; hashes=$(sha256sum "$src"); sha=$(cut -d' ' -f1 <<< "$hashes")
  prefix="$dst/log/$m"
  if [[ -s "$dst/obj/$m.olean" && -f "$prefix.accepted" ]] && grep -Fxq "$sha strict-independent" "$prefix.accepted"; then
    echo "module=$m accepted-reused"; exit 0
  fi
  # Keep original attempt evidence. On explicit retry, create a fresh attempt suffix.
  if [[ -e "$prefix.log" ]]; then
    prefix="$prefix.$(date +%s%N)"
  fi
  wait_started=$(date +%s%N)
  if [[ "$G29_PACK_LOCKED" != 1 ]]; then
    exec 9<"$tools/lean.lock"
    if ! flock -w 360 9; then
      echo "module=$m guard_outcome=timeout"; exit 75
    fi
    until awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo; do
      flock -u 9; sleep 12
      flock -w 360 9 || { echo "module=$m guard_outcome=timeout"; exit 75; }
    done
  else
    awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || return 75
  fi
  acquired=$(date +%s%N)
  echo "module=$m guard_wait_ms=$(( (acquired-wait_started)/1000000 ))"
  python "$old/run_timed.py" "$prefix.strict" timeout "${timeout_flags[@]}" 130 lean -j1 -M3350 -DwarningAsError=true -R "$2" -o "$dst/obj/$m.olean" "$src" > "$prefix.log" 2>&1 || { cat "$prefix.log"; exit 1; }
  if grep -Eq 'sorryAx|Lean.ofReduceBool' "$prefix.log"; then cat "$prefix.log"; exit 1; fi
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || { echo "module=$m guard_outcome=memory-floor"; exit 75; }
  python "$old/run_timed.py" "$prefix.kernel" timeout "${timeout_flags[@]}" 130 leanchecker -v "$m" > "$prefix.kernel.log" 2>&1 || { cat "$prefix.kernel.log"; exit 1; }
  released=$(date +%s%N)
  if [[ "$G29_PACK_LOCKED" != 1 ]]; then flock -u 9; fi
  printf '%s strict-independent\n' "$sha" > "$dst/log/$m.accepted"
  sha256sum "$dst/obj/$m.olean" > "$prefix.olean.sha256"
  echo "$m strict-independent $sha guard_held_ms=$(( (released-acquired)/1000000 ))"
)
rows="$dst/row-split"
if [[ "$G29_PACK_LOCKED" == 1 ]]; then
  [[ "$2" =~ ^[0-9]+$ && "$3" =~ ^[0-9]+$ && -e /proc/self/fd/9 ]] || exit 75
  run "G29Temporal32At520_01LRows$2" "$rows"
  run "G29Temporal32At520_01LRows$3" "$rows"
  exit 0
fi
run G29Temporal32At520_01LData "$rows"
for lo in $(seq 0 64 960); do
  run "G29Temporal32At520_01LRows$lo" "$rows"
done
run G29Temporal32At520_01LRows1024 "$rows"
run G29Temporal32At520_01L "$rows" 
run G29Temporal01LActual32At520Core "$dst"
run G29Temporal01LActual552Joined "$dst"
run G29Small01LeftPolyPrefix552 "$dst"
