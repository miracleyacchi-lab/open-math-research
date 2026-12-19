#!/usr/bin/env bash
# Run from the pinned workspace. The caller supplies a generated module-order file.
# Uses one shared work lock and the same memory floor as the standard replay.
set -euo pipefail
worksp=$PWD
order=$1
audit=/tmp/h3-conn
base="$worksp/h3-recovery-dec19"
export PATH="$base/tools/lean-4.33.1-linux/bin:$PATH"
cd "$worksp/h3-recovered-dec19"
lake env bash -s "$audit" "$base" "$order" <<'INNER'
set -euo pipefail
a=$1 r=$2 order=$3
export LEAN_PATH="$a/obj:$r/obj:$LEAN_PATH"
while IFS= read -r m; do
  [[ $m == CenteredGroupedWidthRange || $m =~ ^CenteredGroupA[0-9]+B[0-9]+N[0-9]+$ ]] || exit 2
  n=0
  while :; do
    set +e
    (
      flock -w 360 9 || exit 51
      awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || exit 51
      if [[ -f "$a/obj/$m.olean" ]] &&
         grep -q 'exit=0$' "$a/logs/$m.strict" "$a/logs/$m.kernel" 2>/dev/null &&
         grep -q 'exit=0$' "$a/logs/$m.strict" &&
         grep -q 'exit=0$' "$a/logs/$m.kernel" &&
         sha256sum -c "$a/logs/$m.pass-source" >/dev/null 2>&1; then
        printf 'REUSE %s\n' "$m"
        exit 0
      fi
      python "$r/run_timed233.py" "$a/logs/$m.strict" timeout 130 lean -j1 -M3350         -DwarningAsError=true -R "$a/src" -o "$a/obj/$m.olean" "$a/src/$m.lean" >"$a/logs/$m.log" 2>&1 || exit 53
      grep -Eq 'sorryAx|Lean.ofReduceBool' "$a/logs/$m.log" && exit 54
      python "$r/run_timed233.py" "$a/logs/$m.kernel" timeout 130 leanchecker -v "$m" >"$a/logs/$m.kernel.log" 2>&1 || exit 55
      sha256sum "$a/src/$m.lean" >"$a/logs/$m.pass-source"
      printf 'PASS %s\n' "$m"
    ) 9>"$r/lean.lock"
    e=$?
    set -e
    if [[ $e == 0 ]]; then break; fi
    if [[ $e != 51 ]]; then printf 'STOP %s status=%s\n' "$m" "$e"; exit "$e"; fi
    n=$((n+1))
    if [[ $n -ge 4 ]]; then printf 'DEFER %s: shared resource guard\n' "$m"; exit 51; fi
    sleep $((n*20))
  done
done <"$order"
INNER
