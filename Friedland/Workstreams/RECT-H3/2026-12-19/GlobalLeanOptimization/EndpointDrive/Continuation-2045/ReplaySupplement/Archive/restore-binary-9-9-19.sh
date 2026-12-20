#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-third-legacy-exact; O=$W/archive-binary-obj
mkdir -p "$O"
export LEAN_PATH="$O:$W/obj:$B/h3-third-geometry-rehydrate/obj:$B/h3-durable-restart/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
test "$(sha256sum "$W/src/FastGF2Data9_9_19.lean" | cut -d' ' -f1)" = 531308cd70f1bedd0d2694a43ac5c2bb20dd19ddafb59344592a789e7461ebbf
# Build missing dependencies only, no re-audit of previous independent passes.
for m in PackedGF2 PackedGF2Fast SmallModGrid BinaryTangent FastBinaryTangent FastGF2Data9_9_19 BinaryThird9919108; do
  [ ! -s "$O/$m.olean" ] || continue
  (
  flock -w 500 9
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
  /usr/bin/time -p timeout 260 lean -j1 -M3350 -DwarningAsError=true -R "$W/src" -o "$O/$m.olean" "$W/src/$m.lean"
  ) 9<"$B/h3-recovery-tools/lean.lock"
  printf '%s restored\n' "$m"
done
