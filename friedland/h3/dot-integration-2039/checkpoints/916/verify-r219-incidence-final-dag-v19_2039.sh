#!/usr/bin/env bash
# SOURCE ONLY, explicit parent-authorized bounded generic proof slot.
# No numerical rank/data generation. Exact original source graph.
set -euo pipefail
if [ "${H3_R5_GENERIC_APPROVED:-}" != 1 ] || [ "$#" -eq 0 ]; then
  echo "Explicit approved nonempty topological module list required"; exit 20
fi
BUDGET="${H3_R5_GENERIC_BUDGET_SECONDS:-120}"
[[ "$BUDGET" =~ ^[0-9]+$ ]] && (( BUDGET>=10 && BUDGET<=360 )) || { echo 'invalid total budget';exit 20; }
W=/workspace/scratch/2ad3bf610b58/h3-dot-fa-lead
F=/workspace/scratch/2ad3bf610b58/h3-dot-fb-lead
C=/workspace/scratch/2ad3bf610b58/h3-dot-fa-window
B=/workspace/scratch/2ad3bf610b58/h3-dot-base-recovery/base
cd "$B/v"; source env65.sh
export LEAN_PATH="$W:$F:$C:$B/old/parent:$B/old/math-full:$LEAN_PATH"
cd "$W"
for m in FAV24Divided2039 FAV24CyclicKernel2039;do
 sha256sum -c "$m.PASS" >/dev/null;grep -Fx "replaying $m" "$m.log"
done
printf '%s  FA-R219IncidenceFinalDAGSourceManifestV19_2039.json\n' '3b7b08f61f8f9b4a17c2bf76141a636cd6453541c84312536cb1fb0dd7205d56'|sha256sum -c -
python - "$@" <<'PYVERIFY'
import json,hashlib,sys,subprocess
from pathlib import Path
D=json.loads(Path('FA-R219IncidenceFinalDAGSourceManifestV19_2039.json').read_text());sh=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();seen=set()
for m in sys.argv[1:]:
 assert m in D and sh(m+'.lean')==D[m]['sourceSHA'] and sh('Check'+m+'.lean')==D[m]['typeSHA']
 assert not Path(m+'.strict.log').exists()
 for l in Path(m+'.lean').read_text().splitlines():
  if l.startswith('import '):
   k=l.split()[1]
   if k in D and k not in seen:
    for f in ([k+'.PASS'] if k=='FAV24IncidenceFixedMarksV6_2039' and m=='FAV24IncidenceFixedMarksV6ExactTypeV2_2039' else [k+'.PASS','Check'+k+'.PASS']):subprocess.run(['sha256sum','-c',f],check=True,stdout=subprocess.DEVNULL)
 seen.add(m)
PYVERIFY
audit_axioms(){
  python - "$1" "$2" <<'PY'
import sys,re
from pathlib import Path
source,log=map(Path,sys.argv[1:]);s=source.read_text();l=log.read_text()
assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool',l)
expected=len(re.findall(r'^\s*#print axioms\s+',s,re.M))
found=list(re.finditer(r"depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms",l,re.S))
assert len(found)==expected and expected>0,(expected,len(found))
allow={'propext','Classical.choice','Quot.sound'}
for m in found:
    if m.group(1):
        assert {x.strip() for x in m.group(1).split(',')}<=allow,m.group(0)
PY
}
(
flock -n -x 9 || { echo LOCK_BUSY;exit 21; }
deadline=$(( $(date +%s)+BUDGET ))
remaining(){
  local sec=$((deadline-$(date +%s)))
  ((sec>0)) || { echo 'total slot deadline' >&2;return 1; }
  if ((sec>120));then sec=120;fi
  echo "$sec"
}
gate(){
  awk '/MemAvailable/{if($2<7500000)exit 1}' /proc/meminfo
  test "$(df -Pk . | awk 'NR==2 {print $4}')" -ge 1677722
}
for m in "$@"; do
  gate || { echo 'resource gate';exit 2; }
  if [ -f "$m.PASS" ] && sha256sum -c "$m.PASS" >/dev/null && [ -f "Check$m.PASS" ] && sha256sum -c "Check$m.PASS" >/dev/null; then
    echo "Exact prior PASS; no replay: $m";continue
  fi
  if [ -e "$m.strict.log" ] || [ -e "$m.PASS" ]; then
    echo "PRIOR LOG OR ACCEPTED CORE: preserve, changed-source/type-only route separately approved";exit 22
  fi
  timeout "$(remaining)s" python "$ROOT65/time65.py" "$m.strict.stats" "$ROOT65/runtime/bin/lean" \
    --load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false \
    -o "$m.olean" "$m.lean" > "$m.strict.log" 2>&1 || { cat "$m.strict.log";exit 1; }
  cat "$m.strict.log"; audit_axioms "$m.lean" "$m.strict.log"
  gate || exit 2
  timeout "$(remaining)s" python "$ROOT65/time65.py" "$m.K.stats" "$ROOT65/runtime/bin/leanchecker" -v "$m" > "$m.K.log" 2>&1 || { tail -20 "$m.K.log";exit 1; }
  grep -Fx "replaying $m" "$m.K.log"
  sha256sum "$m".{lean,olean,strict.log,strict.stats,K.log,K.stats} > "$m.PASS"
  gate || exit 2
  t="Check$m"
  timeout "$(remaining)s" python "$ROOT65/time65.py" "$t.stats" "$ROOT65/runtime/bin/lean" \
    --load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false \
    -o "$t.olean" "$t.lean" > "$t.log" 2>&1 || { cat "$t.log";exit 1; }
  cat "$t.log"; audit_axioms "$t.lean" "$t.log"
  gate || exit 2
  timeout "$(remaining)s" python "$ROOT65/time65.py" "$t.K.stats" "$ROOT65/runtime/bin/leanchecker" -v "$t" > "$t.K.log" 2>&1 || { tail -20 "$t.K.log";exit 1; }
  grep -Fx "replaying $t" "$t.K.log"
  sha256sum "$t".{lean,olean,stats,log,K.log,K.stats} > "$t.PASS"
  echo "ACTUAL STRICT/K/TYPE/TYPEK/STANDARD3 PASS $m"
done
) 9> /workspace/scratch/2ad3bf610b58/h3-dot-lean.lock
