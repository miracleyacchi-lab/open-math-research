#!/usr/bin/env bash
set -euo pipefail
base="$(pwd)"
r="$base/h3-recovery-dec19"
export PATH="$r/tools/lean-4.33.1-linux/bin:$PATH"
cd "$base/h3-recovered-dec19"
lake env bash -c '
set -euo pipefail
a=/tmp/centered-next; r=$1
export LEAN_PATH="$a/obj:$a/cache-union:/tmp/centered-overlap-readonly.X1e8L2:/tmp/h3-conn/obj:/tmp/h3-wide-bestevidence:/tmp/h3-mid-evidence/obj:/tmp/h3-next/obj:$r/obj:$LEAN_PATH"
for m in CenteredPairedWidth45_95 CenteredPaired99Selection CenteredPairedWidth29_33 CenteredPaired133Selection CenteredPairedWidth35_37 CenteredPaired155Selection CenteredPairedWidth41_42 CenteredPaired43_75_205Selection CenteredPairedWidth43_75 CenteredPaired46_74_222Selection CenteredPairedWidth46_74 CenteredPaired46_75_225Selection CenteredPairedWidth46_75 CenteredPaired46_98_267Selection CenteredPairedWidth46_98 CenteredPaired47_47_177Selection CenteredPairedWidth47_47 CenteredPaired25_26_80Selection CenteredPairedWidth25_26 CenteredPaired30_32_99Selection CenteredPairedWidth30_32 CenteredPaired35_38_118Selection CenteredPairedWidth35_38 CenteredPaired40_59_164Selection CenteredPairedWidth40_59; do
 if [ -f "$a/obj/$m.olean" ] && grep -qs "exit=0$" "$a/log/$m.strict" && grep -qs "exit=0$" "$a/log/$m.kernel"; then
   continue
 fi
 (
   flock -w 220 9
   awk "/^MemAvailable:/ {exit \$2<4450000?1:0}" /proc/meminfo
   if ! [ -f "$a/obj/$m.olean" ] || ! grep -qs "exit=0$" "$a/log/$m.strict"; then
     python "$r/run_timed233.py" "$a/log/$m.strict" timeout 55 lean -j1 -M3350 -DwarningAsError=true -R "$a/src" -o "$a/obj/$m.olean" "$a/src/$m.lean" >"$a/log/$m.strict.log" 2>&1 || { cat "$a/log/$m.strict.log"; exit 1; }
     ! grep -E "sorryAx|Lean.ofReduceBool" "$a/log/$m.strict.log"
   fi
   python "$r/run_timed233.py" "$a/log/$m.kernel" timeout 55 leanchecker -v "$m" >"$a/log/$m.kernel.log" 2>&1 || { cat "$a/log/$m.kernel.log"; exit 1; }
 ) 9<"$r/lean.lock"
 printf "%s " "$m"; paste -d" " "$a/log/$m.strict" "$a/log/$m.kernel"
done
' _ "$r"
