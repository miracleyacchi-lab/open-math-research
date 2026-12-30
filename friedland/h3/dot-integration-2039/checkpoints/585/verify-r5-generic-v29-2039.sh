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
# Immutable exact source and actual dependency/checkpoint preflight.
python - "$@" <<'PY'
import json,sys,hashlib,subprocess
from pathlib import Path
p=Path('FA-R5ExactAssembly-ImmutableDAGV27-2039.json')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='604faca2ad71bf5bc80f3550ed20960be03063436640c1dce1ee02fce9185dc4'
D=json.loads(p.read_text());mods={x['module']:x for x in D['ordered']}
order={x:i for i,x in enumerate(mods)};requested=sys.argv[1:]
assert len(requested)==len(set(requested)) and all(x in mods for x in requested)
assert [order[x] for x in requested]==sorted(order[x] for x in requested)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
verified=set()
def accept(m):
    if m in verified:return
    for f in [m+'.PASS','Check'+m+'.PASS']:
        assert Path(f).is_file(),f
        subprocess.run(['sha256sum','-c',f],check=True,stdout=subprocess.DEVNULL)
    assert sha(m+'.lean')==mods[m]['sourceSHA']
    assert sha('Check'+m+'.lean')==mods[m]['typeSourceSHA']
    for line in Path(m+'.lean').read_text().splitlines():
        if line.startswith('import '):
            for imp in line.split()[1:]:
                if imp in mods:
                    assert order[imp]<order[m]
                    accept(imp)
                else:assert imp in D['external'],imp
    verified.add(m)
seen=set()
for m in requested:
    assert sha(m+'.lean')==mods[m]['sourceSHA']
    assert sha('Check'+m+'.lean')==mods[m]['typeSourceSHA']
    for line in Path(m+'.lean').read_text().splitlines():
        if line.startswith('import '):
            for imp in line.split()[1:]:
                if imp in mods:
                    assert order[imp]<order[m]
                    if imp not in seen:accept(imp)
                else:assert imp in D['external'],imp
    seen.add(m)
for x in D['external'].values():
    if x:assert sha(x['path'])==x['sha']
PY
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
