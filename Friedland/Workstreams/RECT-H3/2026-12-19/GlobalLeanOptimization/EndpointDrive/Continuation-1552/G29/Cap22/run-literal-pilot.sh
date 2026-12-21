#!/bin/bash
set -euo pipefail
p=$PWD
q="$p/h3-publish-1552/G29/Cap22"
r="$p/h3-g29-rehydrate"
tools="$p/h3-recovery-tools"
export PATH="$tools/lean-4.33.1-linux/bin:$PATH"
cd "$p/h3-restored-v4"
export LEAN_PATH="$q/obj:$r/obj:$(lake env printenv LEAN_PATH)"
for m in G29Cap22LargestLiteral936 G29Cap22LiteralChunk936; do
start=$(date +%s%N)
(
exec 9<"$tools/lean.lock"
flock -w 120 9
acq=$(date +%s%N)
echo "$m guard_wait_ms=$(( (acq-start)/1000000 ))"
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python "$r/run_timed.py" "$q/log/$m.strict" timeout 22 lean -j1 -M3350 -DwarningAsError=true -R "$q" -o "$q/obj/$m.olean" "$q/$m.lean" > "$q/log/$m.log" 2>&1 || continue
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$q/log/$m.log"
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python "$r/run_timed.py" "$q/log/$m.kernel" timeout 22 leanchecker -v "$m" > "$q/log/$m.kernel.log" 2>&1 || continue
rel=$(date +%s%N)
echo "$m guard_held_ms=$(( (rel-acq)/1000000 ))"
flock -u 9
sha256sum "$q/$m.lean" "$q/obj/$m.olean" "$q/log/$m".{strict,kernel,log,kernel.log} > "$q/log/$m.SHA256"
)
done
