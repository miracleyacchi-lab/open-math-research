#!/bin/bash
set -euo pipefail
p=$PWD
q="$p/h3-publish-1248/G29/Pilot"
old="$p/h3-g29-rehydrate"
dst="$old/left32/next552"
tools="$p/h3-recovery-tools"
mkdir -p "$q"/{obj,log}
m="$1"
export PATH="$tools/lean-4.33.1-linux/bin:$PATH"
cd "$p/h3-restored-v4"
export LEAN_PATH="$q/obj:$dst/obj:$old/left32/next520/obj:$old/left32/next488/obj:$old/left32/next456/obj:$old/left32/next424/obj:$old/left32/next392/obj:$old/left32/next360/obj:$old/left32/next328/obj:$old/left32/next296/obj:$old/left32/next264/obj:$old/left32/next232/obj:$old/obj:$(lake env printenv LEAN_PATH)"
l="$q/log/$m.$(date +%s%N)"
src="$q/$m.lean"
start=$(date +%s%N)
exec 9<"$tools/lean.lock"
flock -w 140 9
acq=$(date +%s%N)
echo "$m guard_wait_ms=$(( (acq-start)/1000000 ))"
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python "$old/run_timed.py" "$l.strict" timeout 25 lean -j1 -M3350 -DwarningAsError=true -R "$q" -o "$q/obj/$m.olean" "$src" > "$l.log" 2>&1
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$l.log"
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python "$old/run_timed.py" "$l.kernel" timeout 25 leanchecker -v "$m" > "$l.kernel.log" 2>&1
rel=$(date +%s%N)
echo "$m guard_held_ms=$(( (rel-acq)/1000000 ))"
flock -u 9
sha256sum "$src" "$q/obj/$m.olean" "$l".{strict,kernel,log,kernel.log} > "$l.SHA256"
