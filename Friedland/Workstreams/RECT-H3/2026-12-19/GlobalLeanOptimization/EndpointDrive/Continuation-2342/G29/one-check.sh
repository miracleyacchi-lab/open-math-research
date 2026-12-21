#!/bin/bash
set -euo pipefail
p=$PWD
o="$p/h3-publish-2342/G29"; r="$p/h3-g29-rehydrate"
tools="$p/h3-recovery-tools"
export PATH="$tools/lean-4.33.1-linux/bin:$PATH"
cd "$p/h3-restored-v4"
export LEAN_PATH="$o/obj:$p/h3-publish-2320/G29/obj:$p/h3-publish-2320/Cyclic/obj:$p/h3-publish-2258/Cyclic/obj:$p/h3-publish-2258/G29/obj:$r/obj:$p/h3-band-rehydrate/obj:$p/h3-fivecore-poles/obj:$(lake env printenv LEAN_PATH):$p/h3-d8-official-prep-2232/merged-k-regular"
m="$1"; src="$o/Source/$m.lean"; [[ -f "$src" ]] || src="$p/h3-publish-2320/G29/Source/$m.lean"; b="$o/log/$m"
sha=$(sha256sum "$src" | cut -d' ' -f1)
if [[ -s "$o/obj/$m.olean" && -s "$b.accepted" ]] && grep -Fxq "$sha strict22-independent" "$b.accepted"; then echo "$m accepted-reused"; exit; fi
if [[ -e "$b.log" ]]; then b="$b.$(date +%s%N)"; fi
# Optional tranche deadline gates new proof starts, not resource limits.
before_checkpoint() {
  if [[ -s "$o/CHECKPOINT-CUTOFF" ]] && (( $(date +%s) >= $(cat "$o/CHECKPOINT-CUTOFF") )); then
    echo "tranche cutoff before new $m proof"
    exit 75
  fi
}
before_checkpoint
if [[ "${G29_PAIRED_HELD:-0}" == 1 ]]; then
  [[ "$(readlink /proc/self/fd/9)" == "$tools/lean.lock" ]]
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
  acq=$(date +%s%N)
  wait_ms=${G29_PAIRED_WAIT_MS:-0}
else
  start=$(date +%s%N)
  exec 9<"$tools/lean.lock"
  flock -w 180 9
  until awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo; do flock -u 9; sleep 12; flock -w 180 9; done
  before_checkpoint
  acq=$(date +%s%N)
  wait_ms=$(( (acq-start)/1000000 ))
fi
echo "module=$m guard_wait_ms=$wait_ms"
python "$r/run_timed.py" "$b.strict" timeout 22 lean -j1 -M3350 -DwarningAsError=true -R "$(dirname "$src")" -o "$o/obj/$m.olean" "$src" > "$b.log" 2>&1
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$b.log"
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python "$r/run_timed.py" "$b.kernel" timeout 17 leanchecker -v "$m" > "$b.kernel.log" 2>&1
held=$(date +%s%N)
if [[ "${G29_PAIRED_HELD:-0}" != 1 ]]; then flock -u 9; fi
sha256sum "$src" "$o/obj/$m.olean" "$b".{strict,kernel,log,kernel.log} > "$b.SHA256"
printf '%s strict22-independent\n' "$sha" > "$o/log/$m.accepted"
echo "$m strict22-independent $sha guard_held_ms=$(( (held-acq)/1000000 ))"
