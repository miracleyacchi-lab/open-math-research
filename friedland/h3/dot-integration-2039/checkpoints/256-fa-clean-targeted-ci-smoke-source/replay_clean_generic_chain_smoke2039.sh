#!/bin/bash
# SOURCE ONLY future clean targeted CI/local replay. No workflow changes, network, Library secrets, or original proof replay.
# Prerequisite exact fixed base objects and pinned runtime/std at paths in RESTORE-SMOKE-PLAN.json.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/../.." && pwd)};S=$(cd "$(dirname "$0")" && pwd);B=$R/h3-dot-base-recovery/base/v;V=$R/h3-dot-integration-verified
[[ $# -eq 2 && -d "$1" && ! -e "$2" ]] || { echo 'usage: exact generic archive-root fresh output';exit 5; };archive=$(cd "$1" && pwd);W=$2
(cd "$S";sha256sum -c RESTORE-SMOKE-SOURCE.sha256)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo lock_busy_no_run;exit 5; };mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 7864320 ]] || { echo insufficient_mem_no_run;exit 5; };free=$(df -PB1 "$R" | awk 'NR==2{print $4}');[[ $free -ge 1644167168 ]] || { echo disk_floor_no_run;exit 5; }
python "$S/extract_generic_chain_for_clean_smoke2039.py" "$R" "$S" "$archive" "$W";W=$(cd "$W" && pwd)
cp "$S/BuildRestoredGenericExactAlias2039.lean" "$S/RawCompareRestoredGenericExactAlias2039.lean" "$S/CLEAN-PLAN.json" "$W/"
printf 'mem_available_kib=%s\nlean_cap_mib=6000\nfree_disk_bytes=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
F=$V/selected-finite-core-2039-v1;DA=$V/selected-DP29-stage-A2039-v1;DB=$V/selected-DP29-stage-B2039-v1;DC=$V/selected-DP29-stage-C2039-v1;SUP=$V/fa1335-rate-support57-2039-v1
cd "$B";source env65.sh;export LEAN_PATH="$W:$W/restored/C:$W/restored/B:$W/restored/A:$W/restored/Packet:$SUP:$DC:$DB:$DA:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
python - <<'PY' > resolved-import-paths.txt
import os,json,hashlib
from pathlib import Path
paths=[Path(x).resolve() for x in os.environ['LEAN_PATH'].split(':') if x];meta=json.loads(Path('restored-paths.json').read_text());print('LEAN_PATH',os.environ['LEAN_PATH'])
for m in meta['restored']:
 expected=Path(m['restored_object_path']).resolve();found=[(d/m['object']).resolve() for d in paths if (d/m['object']).is_file()];assert found==[expected],(m['label'],found,expected)
 assert hashlib.sha256(expected.read_bytes()).hexdigest()==m['object_sha256'];print('RESTORED_MODULE',m['object'],expected,m['object_sha256'])
for m in meta['fixed_base']:
 expected=Path(m['actual_dir'],m['object']).resolve();found=[(d/m['object']).resolve() for d in paths if (d/m['object']).is_file()];assert found==[expected],(m['label'],found,expected);print('FIXED_BASE_MODULE',m['object'],expected,m['object_sha256'])
print('NO ORIGINAL GENERIC OBJECT ON SEARCH PATH')
PY
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000);module=RestoredFA1335GenericChainSmokeV22039;raw="$W/restored/C/SelectedActualFA1335GenericGeometryC2039.olean"
set +e
python "$S/run_monitored.py" 45 lean "${opts[@]}" --run BuildRestoredGenericExactAlias2039.lean "$raw" > smoke.generated.strict.log 2>&1;s=$?;r=not_run;k=not_run
if [[ $s == 0 ]];then python "$S/run_monitored.py" 20 lean -j1 -M1536 --run RawCompareRestoredGenericExactAlias2039.lean "$raw" "$W/$module.olean" > smoke.raw-exact-type.log 2>&1;r=$?;fi
if [[ $s == 0 && $r == 0 ]];then python "$S/run_monitored.py" 45 leanchecker -v "$module" > smoke.independent.kernel 2>&1;k=$?;fi
set -e
printf 'strict_generated_alias_exit=%s\nraw_exact_type_value_exit=%s\nK_exit=%s\n' "$s" "$r" "$k" > smoke.status.txt;cat smoke.status.txt;cat smoke.generated.strict.log
if [[ -f smoke.raw-exact-type.log ]];then cat smoke.raw-exact-type.log;fi
if [[ -f smoke.independent.kernel ]];then cat smoke.independent.kernel;fi
[[ $s == 0 && $r == 0 && $k == 0 ]] || { echo 'clean smoke stopped; preserve evidence, no identical retry';exit 6; }
grep -Fx 'RAW EXACT ALIAS LEVEL PARAMS AND TYPE AST PASS; ORIGINAL CONST VALUE PASS; own declarations=1' smoke.raw-exact-type.log;grep -Fx "replaying $module" smoke.independent.kernel;grep -Fx 'NO ORIGINAL GENERIC OBJECT ON SEARCH PATH' resolved-import-paths.txt
python - <<'PY'
from pathlib import Path
import hashlib
log=Path('smoke.generated.strict.log').read_text();assert 'RESTORED ORIGINAL LITERAL RAW LEVEL/TYPE/VALUE PASS' in log and 'EXACT GENERATED ALIAS LITERAL LEVEL/TYPE PASS' in log and log.count('AXIOMS ')==2
p=Path('CLEAN-RESTORE-SMOKE-ACCEPTED.sha256');assert not p.exists();paths=sorted(f for f in Path('.').rglob('*') if f.is_file());assert p not in paths;rows=[(hashlib.sha256(f.read_bytes()).hexdigest(),str(f)) for f in paths]
with p.open('x') as out:out.write(''.join(f'{h}  {n}\n' for h,n in rows))
assert all(hashlib.sha256(Path(n).read_bytes()).hexdigest()==h for h,n in rows)
print('CLEAN DISTINCT ARCHIVE RESTORE EXACT GENERATED ALIAS TYPE/CONST/K PASS; fixed base still required, NOT full offline or official H3 closure')
PY
