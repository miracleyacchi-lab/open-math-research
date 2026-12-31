#!/bin/bash
set -euo pipefail
ROOT=/workspace/scratch/2ad3bf610b58
W="$ROOT/h3-dot-2039/restore-R219-grid-actual-2039"
B="$ROOT/h3-dot-base-recovery/base"
cd "$W"
printf '%s  %s\n' '06ee1353adb103e475bf011c7e39b0278d355ad2e31f368b658e180a18205b10' H3_Dot_FA_R219GridSpanActual2039.zip 'd7ab66cbdb88ab262eb85be782126febdf73878af5578f9637de7466ba981429' H3_Dot_FA_R219FixedMarksV6Actual2039.zip |sha256sum -c -
(cd grid;sha256sum -c SHA256SUMS)
(cd marks;sha256sum -c SHA256SUMS)
exec 9>"$ROOT/h3-dot-lean.lock";flock -n 9
awk '/MemAvailable/{if($2<7500000)exit 1}' /proc/meminfo
test "$(df -Pk . | awk 'NR==2 {print $4}')" -ge 1677722
cd "$B/v";source env65.sh
export LEAN_PATH="$W/grid:$W/marks:$ROOT/h3-dot-fa-lead:$ROOT/h3-dot-fb-lead:$ROOT/h3-dot-fa-window:$B/old/parent:$B/old/math-full:$LEAN_PATH"
cd "$W"
timeout 60s "$ROOT65/runtime/bin/leanchecker" -v FAV24R219IncidenceFinalLocalFillV4_2039 > restored-grid.K.log 2>&1
grep -Fx 'replaying FAV24R219IncidenceFinalLocalFillV4_2039' restored-grid.K.log
timeout 60s "$ROOT65/runtime/bin/lean" --load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o RestoreR219ExactType.olean RestoreR219ExactType.lean > restored-grid.type.log 2>&1
cat restored-grid.type.log
grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' restored-grid.type.log
timeout 60s "$ROOT65/runtime/bin/leanchecker" -v RestoreR219ExactType > restored-grid.type.K.log 2>&1
grep -Fx 'replaying RestoreR219ExactType' restored-grid.type.K.log
echo 'ACTUAL separate-dir root SHA/strict type/K/typeK PASS; existing pinned dependency overlay, not full offline.'
