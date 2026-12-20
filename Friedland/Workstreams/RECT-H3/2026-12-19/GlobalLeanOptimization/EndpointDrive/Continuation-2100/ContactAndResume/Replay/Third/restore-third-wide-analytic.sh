#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-third-legacy-exact; O=$W/wide-analytic-obj
mkdir -p "$O"
export LEAN_PATH="$O:$W/obj:$B/h3-third-geometry-rehydrate/obj:$B/h3-durable-restart/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
python3 - "$W/src" > "$W/wide-analytic-order.txt" <<'PY'
import os,re,sys
from pathlib import Path
S=Path(sys.argv[1]); P=[Path(p) for p in os.environ['LEAN_PATH'].split(':')]; seen=set()
def go(n):
 if n in seen or any((p/(n.replace('.','/')+'.olean')).is_file() for p in P): return
 seen.add(n); f=S/(n+'.lean')
 if not f.is_file():
  if n.startswith(('Mathlib.','Lean.','Std.')): return
  raise SystemExit('MISSING '+n)
 for k in re.findall(r'^import ([\w.]+)',f.read_text(),re.M): go(k)
 print(n)
for n in ('EarlyThirdAnalyticGrid100','ThirdFourGrid103'): go(n)
PY
while read -r m; do
 sha=$(git hash-object "$W/src/$m.lean")
 printf '%s %s\n' "$m" "$sha"
 (
 flock -w 500 9
 awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
 timeout 120 lean -j1 -M3350 -DwarningAsError=true -R "$W/src" -o "$O/$m.olean" "$W/src/$m.lean"
 ) 9<"$B/h3-recovery-tools/lean.lock"
 printf '%s restored\n' "$m"
done < "$W/wide-analytic-order.txt"
