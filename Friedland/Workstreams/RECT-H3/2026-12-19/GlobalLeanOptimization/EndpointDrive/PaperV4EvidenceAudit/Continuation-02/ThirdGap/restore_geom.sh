#!/usr/bin/env bash
set -euo pipefail
base=$1; C="$base/h3-third-geometry-rehydrate"
export LEAN_PATH="$C/obj:$base/h3-durable-restart/obj:$base/h3-g29-rehydrate/obj:$base/h3-band-rehydrate/obj:$LEAN_PATH"
python3 - "$C" "$LEAN_PATH" <<'PY' > "$C/module-order.txt"
import re, sys
from pathlib import Path
d=Path(sys.argv[1]); external=[Path(p) for p in sys.argv[2].split(':') if p]
done=set(); active=set()
def visit(n):
  if n in done:return
  if n in active:raise ValueError(n)
  p=d.joinpath(n+'.lean')
  if not p.is_file():
    if not any(q.joinpath(*n.split('.')).with_suffix('.olean').is_file() for q in external):
      print('missing',n,file=sys.stderr)
    return
  active.add(n)
  for l in re.findall(r'^import\s+([^\n]+)',p.read_text(),re.M):
    for x in l.split('--',1)[0].split():visit(x)
  active.remove(n); done.add(n); print(n)
visit('ThirdAllocationPacketDispatchNext')
PY
cd "$C"
while read -r m; do
 [ ! -s "$C/obj/$m.olean" ] || continue
 (
  flock 9
  awk '/^MemAvailable:/{exit $2<4450000?1:0}' /proc/meminfo || exit 18
  timeout 220 lean -j1 -M3350 -o "$C/obj/$m.olean" "$C/$m.lean"
 ) 9>"$base/h3-recovery-tools/lean.lock" > "$C/log/$m.restore.log" 2>&1
 printf '%s restore-only\n' "$m"
done < "$C/module-order.txt"
