#!/bin/bash
set -euo pipefail
ROOT=/workspace/scratch/2ad3bf610b58
W="$ROOT/h3-dot-2039/restore-R219-grid-actual-2039"
B="$ROOT/h3-dot-base-recovery/base"
cd "$W"
grep -Fx 'replaying FAV24R219IncidenceFinalLocalFillV4_2039' restored-grid.K.log
grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' restored-grid.type.log
exec 9>"$ROOT/h3-dot-lean.lock";flock -n 9
awk '/MemAvailable/{if($2<7500000)exit 1}' /proc/meminfo
test "$(df -Pk . | awk 'NR==2 {print $4}')" -ge 1677722
cd "$B/v";source env65.sh
export LEAN_PATH="$W:$W/grid:$W/marks:$ROOT/h3-dot-fa-lead:$ROOT/h3-dot-fb-lead:$ROOT/h3-dot-fa-window:$B/old/parent:$B/old/math-full:$LEAN_PATH"
cd "$W"
timeout 60s "$ROOT65/runtime/bin/leanchecker" -v RestoreR219ExactType > restored-grid.type.K.v2.log 2>&1
grep -Fx 'replaying RestoreR219ExactType' restored-grid.type.K.v2.log
echo 'ACTUAL separate-dir root SHA/strict type/K/typeK PASS; existing pinned dependency overlay, not full offline.'
