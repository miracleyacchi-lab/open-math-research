#!/usr/bin/env bash
set -euo pipefail
w=$PWD
a="$w/h3-shared-spine-arithmetic"; r="$w/h3-recovery-tools"; t="$w/h3-g29-rehydrate/run_timed.py"
m=SharedSpineActualCharge
export PATH="$r/lean-4.33.1-linux/bin:$PATH"
cd "$w/h3-restored-v4"
(
flock -w 360 9
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
lake env bash -c '
 set -euo pipefail
 a=$1 m=$2 t=$3
 export LEAN_PATH="$a/obj:$a/../h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$LEAN_PATH"
 python3 "$t" "$a/log/$m.strict" timeout 85 lean -j1 -M3350 -DwarningAsError=true -R "$a" -o "$a/obj/$m.olean" "$a/$m.lean" >"$a/log/$m.strict.log" 2>&1
 ! grep -Eq "sorryAx|Lean.ofReduceBool" "$a/log/$m.strict.log" || exit 1
 python3 "$t" "$a/log/$m.kernel" timeout 85 leanchecker -v "$m" >"$a/log/$m.kernel.log" 2>&1
' _ "$a" "$m" "$t"
) 9<"$r/lean.lock"
(cd "$a" && sha256sum "$m.lean" replay.sh log/* >SHA256SUMS)
