#!/usr/bin/env bash
set -euo pipefail
w="$(pwd)"; a="$w/h3-centered-width-recovery/reduced-rank-budget-I"
r="$w/h3-recovery-tools"; t="$w/h3-g29-rehydrate/run_timed.py"
c=/tmp/centered-width-recovery
export PATH="$r/lean-4.33.1-linux/bin:$PATH"
test -f "$c/obj/Target.olean"
cd "$w/h3-restored-v4"
mkdir -p "$a/obj" "$a/log"
lake env bash -c '
set -euo pipefail
a=$1 c=$2 r=$3 t=$4
export LEAN_PATH="$a/obj:$c/obj:$LEAN_PATH"
for m in ThirdReducedSingleCentre ThirdReducedActualBudget; do
 (
  flock -w 360 9
  awk "/^MemAvailable:/ {exit \$2<4450000?1:0}" /proc/meminfo
  if ! [ -f "$a/obj/$m.olean" ] || ! grep -qs "exit=0$" "$a/log/$m.strict"; then
   python3 "$t" "$a/log/$m.strict" timeout 85 lean -j1 -M3350 -DwarningAsError=true -R "$a" -o "$a/obj/$m.olean" "$a/$m.lean" >"$a/log/$m.strict.log" 2>&1 || exit 1
   if grep -Eq "sorryAx|Lean.ofReduceBool" "$a/log/$m.strict.log"; then exit 1; fi
  fi
  if [ "$m" = ThirdReducedActualBudget ] && ! grep -qs "exit=0$" "$a/log/$m.kernel"; then
   python3 "$t" "$a/log/$m.kernel" timeout 85 leanchecker -v "$m" >"$a/log/$m.kernel.log" 2>&1 || exit 1
  fi
 ) 9<"$r/lean.lock" || { cat "$a/log/$m.strict.log" 2>/dev/null; exit 1; }
done
' _ "$a" "$c" "$r" "$t"
