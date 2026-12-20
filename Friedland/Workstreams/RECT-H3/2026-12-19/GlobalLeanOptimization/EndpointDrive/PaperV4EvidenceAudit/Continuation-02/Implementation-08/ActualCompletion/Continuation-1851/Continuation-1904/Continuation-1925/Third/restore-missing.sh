#!/usr/bin/env bash
set -eu
B=$1; W=$B/h3-third-legacy-exact; shift
export LEAN_PATH="$W/obj:$B/h3-third-geometry-rehydrate/obj:$B/h3-durable-restart/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
for m in "$@"; do
  test -s "$W/obj/$m.olean" && continue
  t=$(mktemp "$W/obj/$m.XXXXXX")
  printf 'build-only %s ' "$m"
  (
    flock -w 240 9
    while ! awk '/^MemAvailable:/{exit $2<4450000?1:0}' /proc/meminfo; do sleep 5; done
    cd "$W/src"
    timeout 180 lean -j1 -M3350 -DwarningAsError=true -o "$t" "$m.lean"
  ) 9>"$B/h3-recovery-tools/lean.lock" > "$W/log/$m.build.log" 2>&1 || { rm -f "$t"; echo "failed: $W/log/$m.build.log"; exit 1; }
  mv "$t" "$W/obj/$m.olean"
  sha256sum "$W/src/$m.lean" "$W/obj/$m.olean" "$W/log/$m.build.log" >> "$W/SHA256-RESTORE"
  echo "restored"
done
