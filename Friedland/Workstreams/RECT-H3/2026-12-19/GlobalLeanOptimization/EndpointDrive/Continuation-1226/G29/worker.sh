#!/bin/bash
set -euo pipefail
p=$PWD
q="$p/h3-g29-rehydrate/left32/next520-candidate"
exec 7<"$p/h3-g29-rehydrate/left32-continuation.lock"; flock -n 7
export PATH="$p/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
original="$p/h3-g29-rehydrate/left32/next520"
out="$p/h3-publish-1226/G29"
m=G29Temporal32At520_01LData
src="$q/row-split/$m.lean"
old="$p/h3-g29-rehydrate"
cd "$p/h3-restored-v4"
export LEAN_PATH="$q/obj:$old/left32/next488/obj:$old/left32/next456/obj:$old/left32/next424/obj:$old/left32/next392/obj:$old/left32/next360/obj:$old/left32/next328/obj:$old/left32/next296/obj:$old/left32/next264/obj:$old/left32/next232/obj:$old/obj:$(lake env printenv LEAN_PATH)"
started=$(date +%s%N)
exec 9<"$p/h3-recovery-tools/lean.lock"
flock -w 120 9
until awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo; do flock -u 9; sleep 12; flock -w 120 9; done
acquired=$(date +%s%N)
echo "candidate_guard_wait_ms=$(( (acquired-started)/1000000 ))"
tag="$q/log/$m"
if python "$old/run_timed.py" "$tag.strict" timeout 45 lean -j1 -M3350 -DwarningAsError=true -R "$q/row-split" -o "$q/obj/$m.olean" "$src" > "$tag.log" 2>&1 &&
  ! grep -Eq 'sorryAx|Lean.ofReduceBool' "$tag.log" &&
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo &&
  python "$old/run_timed.py" "$tag.kernel" timeout 40 leanchecker -v "$m" > "$tag.kernel.log" 2>&1; then
  hash=$(sha256sum "$src" | cut -d' ' -f1)
  printf '%s strict-independent\n' "$hash" > "$tag.accepted"
  sha256sum "$q/obj/$m.olean" > "$tag.olean.sha256"
  released=$(date +%s%N)
  echo "$m strict-independent $hash guard_held_ms=$(( (released-acquired)/1000000 ))"
  chosen="$q"
else
  echo candidate_unaccepted_original_fallback
  chosen="$original"
fi
flock -u 9
flock -u 7
exec bash "$chosen/run.sh"
