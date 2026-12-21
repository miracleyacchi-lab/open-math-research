#!/bin/bash
set -euo pipefail
p=$PWD
o="$p/h3-publish-2232/G29/Next1224"; r="$p/h3-g29-rehydrate"
tools="$p/h3-recovery-tools"
export PATH="$tools/lean-4.33.1-linux/bin:$PATH"
cd "$p/h3-restored-v4"
export LEAN_PATH="$o/obj:$p/h3-publish-2123/G29/Next1192/obj:$p/h3-publish-2018/G29/Next1160/obj:$p/h3-publish-1920/G29/Next1128/obj:$p/h3-publish-1854/G29/Next1096/obj:$p/h3-publish-1828/G29/Next1064/obj:$p/h3-publish-1759/G29/Next1032/obj:$p/h3-publish-1732/G29/Next1000/obj:$p/h3-publish-1703/G29/Next968/obj:$p/h3-publish-1703/G29/obj:$r/left32/next872/obj:$r/left32/next840/obj:$r/left32/next808/obj:$r/left32/next776/obj:$r/left32/next744/obj:$r/left32/next712/obj:$r/left32/next680/obj:$r/left32/next648/obj:$r/left32/next616/obj:$r/left32/next584/obj:$r/left32/next552/obj:$r/left32/next520/obj:$r/left32/next488/obj:$r/left32/next456/obj:$r/left32/next424/obj:$r/left32/next392/obj:$r/left32/next360/obj:$r/left32/next328/obj:$r/left32/next296/obj:$r/left32/next264/obj:$r/left32/next232/obj:$r/obj:$(lake env printenv LEAN_PATH)"
m="$1"; src="$o/Source/$m.lean"; b="$o/log/$m"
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
start=$(date +%s%N)
exec 9<"$tools/lean.lock"
flock -w 180 9
until awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo; do flock -u 9; sleep 12; flock -w 180 9; done
before_checkpoint
acq=$(date +%s%N)
echo "module=$m guard_wait_ms=$(( (acq-start)/1000000 ))"
python "$r/run_timed.py" "$b.strict" timeout 22 lean -j1 -M3350 -DwarningAsError=true -R "$o/Source" -o "$o/obj/$m.olean" "$src" > "$b.log" 2>&1
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$b.log"
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python "$r/run_timed.py" "$b.kernel" timeout 17 leanchecker -v "$m" > "$b.kernel.log" 2>&1
held=$(date +%s%N)
flock -u 9
sha256sum "$src" "$o/obj/$m.olean" "$b".{strict,kernel,log,kernel.log} > "$b.SHA256"
printf '%s strict22-independent\n' "$sha" > "$o/log/$m.accepted"
echo "$m strict22-independent $sha guard_held_ms=$(( (held-acq)/1000000 ))"
