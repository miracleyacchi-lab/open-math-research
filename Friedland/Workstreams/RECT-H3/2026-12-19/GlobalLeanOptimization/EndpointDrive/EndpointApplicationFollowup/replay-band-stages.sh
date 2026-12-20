#!/usr/bin/env bash
set -euo pipefail
# Stop scheduling the legacy exhaustive third-gap scan when the proved
# endpoint checker takes over; never affect any other verification lane.
if [[ "${1:-}" == ThirdNegativeAuditA* && -e /tmp/h3-negative-next/pause-legacy ]]; then
  printf 'Legacy third-gap scan paused: endpoint checker takes over.
'
  exit 75
fi
if [[ "${1:-}" == ThirdNegativeFastRows* && -e /tmp/h3-negative-next/pause-fast ]]; then
  printf 'New per-row arithmetic replay paused; preserve current run and compare common constructions.
'
  exit 75
fi
worksp=$PWD
audit=/tmp/h3-conn
base="$worksp/h3-recovery-dec19"
export PATH="$base/tools/lean-4.33.1-linux/bin:$PATH"
cd "$worksp/h3-recovered-dec19"
lake env bash -c '
  set -euo pipefail
  a=$1 r=$2; shift 2
  export LEAN_PATH="$a/obj:/tmp/h3-external-batch/obj:/tmp/h3-wide-bestevidence:/tmp/h3-mid-evidence/obj:/tmp/h3-next/obj:$r/obj:$LEAN_PATH"
  for m in "$@"; do
    (
      flock -w 360 9 || exit $?
      awk "/^MemAvailable:/ {exit \$2<4450000?51:0}" /proc/meminfo || exit $?
      python "$r/run_timed233.py" "$a/logs/$m.strict" timeout 130 lean -j1 -M3350 -DwarningAsError=true -R "$a/src" -o "$a/obj/$m.olean" "$a/src/$m.lean" >"$a/logs/$m.log" 2>&1 || { rc=$?; rm -f "$a/obj/$m.olean" "$a/logs/$m.kernel" "$a/logs/$m.kernel.log"; exit "$rc"; }
      ! grep -Eq "sorryAx|Lean.ofReduceBool" "$a/logs/$m.log" || exit 1
      python "$r/run_timed233.py" "$a/logs/$m.kernel" timeout 130 leanchecker -v "$m" >"$a/logs/$m.kernel.log" 2>&1
    ) 9>"$r/lean.lock" || { rc=$?; if [[ "$rc" == 51 ]]; then exit 51; fi; cat "$a/logs/$m.log"; exit "$rc"; }
    printf "%s strict and independent PASS\n" "$m"
  done
' _ "$audit" "$base" "$@"
