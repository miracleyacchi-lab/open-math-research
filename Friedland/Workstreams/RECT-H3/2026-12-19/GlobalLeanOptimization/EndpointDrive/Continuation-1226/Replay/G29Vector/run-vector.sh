#!/bin/bash
set -euo pipefail
W="$(pwd)"
P="$W/h3-restored-v4"
D="$W/h3-publish-1226/Pending/G29Vector"
L="$W/h3-publish-1226/Diagnostic/G29Vector"
mkdir -p "$D/obj"
export PATH="$W/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$P"
paths="$D/obj:$W/h3-tail-0925/obj:$W/h3-g29-seal-520/20261221T031326Z-22sealed/payload/obj"
for t in 488 456 424 392 360 328 296 264 232; do paths="$paths:$W/h3-g29-rehydrate/left32/next$t/obj"; done
export LEAN_PATH="$paths:$W/h3-g29-rehydrate/obj:$(lake env printenv LEAN_PATH)"
exec 9<"$W/h3-recovery-tools/lean.lock"
start=$(date +%s%N)
flock -w 350 9
acquired=$(date +%s%N)
printf 'wait_ms=%s\n' "$(((acquired-start)/1000000))"
for m in G29Small01ExactLeftVector1226; do
M="$L/$m"; mkdir -p "$M"
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python3 "$W/h3-g29-rehydrate/run_timed.py" "$M/strict.metric" timeout 45 lean -j1 -M3350 -DwarningAsError=true -R "$D" -o "$D/obj/$m.olean" "$D/$m.lean" >"$M/strict.log" 2>&1 || { cat "$M/strict.log"; exit 1; }
grep -q 'depends on axioms' "$M/strict.log"
if grep -Eq 'sorryAx|Lean.ofReduceBool' "$M/strict.log"; then exit 2; fi
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python3 "$W/h3-g29-rehydrate/run_timed.py" "$M/kernel.metric" timeout 45 leanchecker -v "$m" >"$M/kernel.log" 2>&1
sha256sum "$D/$m.lean" "$D/obj/$m.olean" "$M"/{strict,kernel}.{metric,log} >"$M/ACCEPTED-SHA256"
done
printf 'held_ms=%s\n' "$((($(date +%s%N)-acquired)/1000000))"
