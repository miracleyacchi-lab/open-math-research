#!/usr/bin/env bash
set -euo pipefail
cd "${CHECK_DIR:?}"
name="${MODULE:?}"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
(
  flock -w 1100 9
  while (( $(awk '/^MemAvailable:/{print $2}' /proc/meminfo) < 4450000 )); do sleep 2; done
  set +e
  /usr/bin/time -f 'strict exit %x seconds %e peak_rss_kib %M' timeout 135 lean -j1 -M3350 -DwarningAsError=true -o "$name.olean" "$name.lean"
  code=$?
  (( code==0 )) || exit "$code"
  /usr/bin/time -f 'kernel exit %x seconds %e peak_rss_kib %M' timeout 135 leanchecker -v "$name"
) 9>"${H3_LEAN_LOCK:-/tmp/h3-guarded-lean.lock}"
