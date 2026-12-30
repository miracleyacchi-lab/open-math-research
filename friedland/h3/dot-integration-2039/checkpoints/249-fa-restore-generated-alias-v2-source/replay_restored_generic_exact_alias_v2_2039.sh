#!/bin/bash
# SOURCE ONLY changed route after explicit frontend alias V1 failed local namespace/Fintype.
# Kernel-generated ONE exact alias using imported original Const, independent K/raw literal type/value readback.
# Reuse already separately restored generic dirs; no re-extract or original proof replay. Parent slot required.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/../.." && pwd)};D=$R/h3-dot-fa-graft2039;S=$D/generic-restore-smoke-v2-source2039;B=$R/h3-dot-base-recovery/base/v;C=$R/h3-dot-integration-candidates
[[ $# -eq 2 && -d "$1" && ! -e "$2" ]] || { echo 'usage: exact V1 restored-dir fresh V2 W';exit 5; };OLD=$(cd "$1" && pwd);W=$2
(cd "$S";sha256sum -c SOURCE-V2.sha256)
(cd "$OLD";printf '%s  %s\n' '8a100815c37cf191a934cda7fbdf7fc2dca9c84ff17adfcf3a0b097122fd7534' smoke.strict-type.log '519764e2332006e3fc121de6c40a0b83d01683d9230e531e68af721eac3d0b55' restored-paths.json '8ea8256ee263201ed12249db0fcb0ae5712b7a6732a6d0bd750e5e43f8ca3256' resolved-import-paths.txt 'ffd84814cf21387ceb723a382cb40c100ee2fabd0c1184d51a6cf124fca990e6' smoke.status.txt | sha256sum -c -;grep -Fx 'strict_exact_type_exit=1' smoke.status.txt;grep -Fx 'K_exit=not_run' smoke.status.txt;grep -Fx 'NO ORIGINAL GENERIC OBJECT ON SEARCH PATH' resolved-import-paths.txt)
# Verify previously restored bytes and fixed base before a new kernel process.
python - "$OLD" "$R" <<'PY'
import json,hashlib,sys
from pathlib import Path
O=Path(sys.argv[1]).resolve();R=Path(sys.argv[2]).resolve();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();meta=json.loads((O/'restored-paths.json').read_text());assert len(meta['restored'])==4
for m in meta['restored']:
 d=O/'restored'/m['label'];mp=d/m['accepted_manifest'];obj=d/m['object'];assert sha(mp)==m['accepted_manifest_sha256'] and sha(obj)==m['object_sha256']
 for l in mp.read_text().splitlines():h,n=l.split('  ',1);assert sha(d/n)==h
 assert set((d/'stage.status.txt').read_text().splitlines())=={'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}
for m in meta['fixed_base']:
 d=R/m['stage_dir'];mp=d/m['manifest'];assert sha(mp)==m['manifest_sha256'] and sha(d/m['object'])==m['object_sha256']
 for l in mp.read_text().splitlines():h,n=l.split('  ',1);assert sha(d/n)==h
print('V1 four restored generic archives and fixed base exact readback PASS; no re-extraction')
PY
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo lock_busy_no_run;exit 5; };mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 7864320 ]] || { echo insufficient_mem_no_run;exit 5; };free=$(df -PB1 "$R" | awk 'NR==2{print $4}');[[ $free -ge 1614807040 ]] || { echo disk_floor_no_run;exit 5; }
mkdir "$W";W=$(cd "$W" && pwd);cp "$S/"*.lean "$S/SOURCE-V2.sha256" "$S/PLAN-V2.json" "$W/";cp "$OLD/restored-paths.json" "$OLD/RESTORE-SMOKE-PLAN.json" "$W/"
printf 'mem_available_kib=%s\nlean_cap_mib=6000\nfree_disk_bytes=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
V=$R/h3-dot-integration-verified;F=$V/selected-finite-core-2039-v1;DA=$V/selected-DP29-stage-A2039-v1;DB=$V/selected-DP29-stage-B2039-v1;DC=$V/selected-DP29-stage-C2039-v1;SUP=$V/fa1335-rate-support57-2039-v1
cd "$B";source env65.sh;export LEAN_PATH="$W:$OLD/restored/C:$OLD/restored/B:$OLD/restored/A:$OLD/restored/Packet:$SUP:$DC:$DB:$DA:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
python - "$OLD" "$R" <<'PY' > resolved-import-paths.txt
import os,json,hashlib,sys
from pathlib import Path
O=Path(sys.argv[1]).resolve();R=Path(sys.argv[2]).resolve();paths=[Path(x).resolve() for x in os.environ['LEAN_PATH'].split(':') if x];meta=json.loads(Path('restored-paths.json').read_text());print('LEAN_PATH',os.environ['LEAN_PATH'])
for m in meta['restored']:
 expected=(O/'restored'/m['label']/m['object']).resolve();found=[(d/m['object']).resolve() for d in paths if (d/m['object']).is_file()];assert found==[expected],(m['label'],found,expected)
 assert hashlib.sha256(expected.read_bytes()).hexdigest()==m['object_sha256'];print('RESTORED_MODULE',m['object'],expected,m['object_sha256'])
for m in meta['fixed_base']:
 expected=(R/m['stage_dir']/m['object']).resolve();found=[(d/m['object']).resolve() for d in paths if (d/m['object']).is_file()];assert found==[expected],(m['label'],found,expected);print('FIXED_BASE_MODULE',m['object'],expected,m['object_sha256'])
print('NO ORIGINAL GENERIC OBJECT ON SEARCH PATH')
PY
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
module=RestoredFA1335GenericChainSmokeV22039;raw="$OLD/restored/C/SelectedActualFA1335GenericGeometryC2039.olean"
set +e
python "$C/run_monitored.py" 45 lean "${opts[@]}" --run BuildRestoredGenericExactAlias2039.lean "$raw" > smoke.generated.strict.log 2>&1;s=$?;r=not_run;k=not_run
if [[ $s == 0 ]];then python "$C/run_monitored.py" 20 lean -j1 -M1536 --run RawCompareRestoredGenericExactAlias2039.lean "$raw" "$W/$module.olean" > smoke.raw-exact-type.log 2>&1;r=$?;fi
if [[ $s == 0 && $r == 0 ]];then python "$C/run_monitored.py" 45 leanchecker -v "$module" > smoke.independent.kernel 2>&1;k=$?;fi
set -e
printf 'strict_generated_alias_exit=%s\nraw_exact_type_value_exit=%s\nK_exit=%s\n' "$s" "$r" "$k" > smoke.status.txt;cat smoke.status.txt;cat smoke.generated.strict.log
if [[ -f smoke.raw-exact-type.log ]];then cat smoke.raw-exact-type.log;fi
if [[ -f smoke.independent.kernel ]];then cat smoke.independent.kernel;fi
[[ $s == 0 && $r == 0 && $k == 0 ]] || { echo 'V2 smoke stopped, preserve actual logs; no identical retry';exit 6; }
grep -Fx 'RAW EXACT ALIAS LEVEL PARAMS AND TYPE AST PASS; ORIGINAL CONST VALUE PASS; own declarations=1' smoke.raw-exact-type.log
grep -Fx "replaying $module" smoke.independent.kernel;grep -Fx 'NO ORIGINAL GENERIC OBJECT ON SEARCH PATH' resolved-import-paths.txt
python - <<'PY'
from pathlib import Path
import hashlib
log=Path('smoke.generated.strict.log').read_text();assert 'RESTORED ORIGINAL LITERAL RAW LEVEL/TYPE/VALUE PASS' in log and 'EXACT GENERATED ALIAS LITERAL LEVEL/TYPE PASS' in log and log.count('AXIOMS ')==2
p=Path('RESTORE-SMOKE-V2-ACCEPTED.sha256');assert not p.exists();paths=sorted(f for f in Path('.').iterdir() if f.is_file());assert p not in paths;rows=[(hashlib.sha256(f.read_bytes()).hexdigest(),f.name) for f in paths]
with p.open('x') as out:out.write(''.join(f'{h}  {n}\n' for h,n in rows))
assert all(hashlib.sha256(Path(n).read_bytes()).hexdigest()==h for h,n in rows)
print('DISTINCT ARCHIVE RESTORE EXACT GENERATED ALIAS TYPE/CONST/K PASS; no prior generic proof replay; fixed base still required; not full offline')
PY
