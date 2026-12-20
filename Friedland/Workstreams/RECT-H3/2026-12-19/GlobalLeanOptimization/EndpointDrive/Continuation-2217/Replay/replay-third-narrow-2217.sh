#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-third-legacy-exact; O=$W/wide-analytic-obj
export LEAN_PATH="$O:$W/archive-binary-obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$B/h3-third-geometry-rehydrate/obj:$B/h3-durable-restart/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
while read -r m; do
  [[ -s "$O/$m.olean" ]] && continue
  echo "$m $(git hash-object "$W/src/$m.lean")"
  rc=81
  for pass in 1 2 3; do
    rc=0
    (
       flock -w 500 9 || exit 81
       [[ -s "$O/$m.olean" ]] && exit 0
       awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || exit 81
       tmp="$O/.$m-$$.olean"; trap 'rm -f "$tmp"' EXIT
       timeout 120 lean -j1 -M3350 -DwarningAsError=true -R "$W/src" -o "$tmp" "$W/src/$m.lean" >/tmp/third-narrow-"$m".log 2>&1 || { cat /tmp/third-narrow-"$m".log; exit 82; }
       cat /tmp/third-narrow-"$m".log
       ! grep -Eq 'sorryAx|Lean.ofReduceBool' /tmp/third-narrow-"$m".log || exit 82
       mv "$tmp" "$O/$m.olean"
    ) 9<"$B/h3-recovery-tools/lean.lock" || rc=$?
    case $rc in 0) echo "$m restored"; break;; 81) echo "$m guard waiting"; sleep 20;; *) echo "$m failed"; break;; esac
  done
  if [ "$rc" != 0 ]; then exit "$rc"; fi
done < "$W/third-narrow-2217.order"
