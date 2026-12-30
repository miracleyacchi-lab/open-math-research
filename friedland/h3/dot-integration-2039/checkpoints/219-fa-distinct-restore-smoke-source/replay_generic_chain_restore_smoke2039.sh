#!/bin/bash
# SOURCE ONLY. Distinct new-dir restore then ONE exact original signature alias and independent K of the tiny smoke module.
# Requires parent approved slot. No original generic object import, no generic proof recomputation.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/../.." && pwd)};D=$R/h3-dot-fa-graft2039;S=$D/generic-restore-smoke-source2039-v1;B=$R/h3-dot-base-recovery/base/v;C=$R/h3-dot-integration-candidates
[[ $# -eq 2 && -d "$1" && ! -e "$2" ]] || { echo 'usage: archive-root fresh-W';exit 5; };archive=$(cd "$1" && pwd);W=$2
(cd "$S";sha256sum -c RESTORE-SMOKE-SOURCE.sha256)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo lock_busy_no_run;exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 7864320 ]] || { echo insufficient_mem_no_run;exit 5; };free=$(df -PB1 "$R" | awk 'NR==2{print $4}');[[ $free -ge 1644167168 ]] || { echo disk_floor_no_run;exit 5; }
python "$S/extract_generic_chain_for_smoke2039.py" "$R" "$S" "$archive" "$W";W=$(cd "$W" && pwd)
printf 'mem_available_kib=%s\nlean_cap_mib=6000\nfree_disk_bytes=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
V=$R/h3-dot-integration-verified;F=$V/selected-finite-core-2039-v1;DA=$V/selected-DP29-stage-A2039-v1;DB=$V/selected-DP29-stage-B2039-v1;DC=$V/selected-DP29-stage-C2039-v1;SUP=$V/fa1335-rate-support57-2039-v1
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
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python "$C/run_monitored.py" 45 lean "${opts[@]}" -o RestoredFA1335GenericChainSmoke2039.olean RestoredFA1335GenericChainSmoke2039.lean > smoke.strict-type.log 2>&1;s=$?;k=not_run
if [[ $s == 0 ]];then python "$C/run_monitored.py" 45 leanchecker -v RestoredFA1335GenericChainSmoke2039 > smoke.independent.kernel 2>&1;k=$?;fi
set -e
printf 'strict_exact_type_exit=%s\nK_exit=%s\n' "$s" "$k" > smoke.status.txt;cat smoke.status.txt;tail -18 smoke.strict-type.log
if [[ -f smoke.independent.kernel ]];then cat smoke.independent.kernel;fi
[[ $s == 0 && $k == 0 ]] || { echo 'RESTORE SMOKE STOPPED; preserve exact evidence, no repeat';exit 6; }
grep -Fx 'replaying RestoredFA1335GenericChainSmoke2039' smoke.independent.kernel;grep -Fx 'NO ORIGINAL GENERIC OBJECT ON SEARCH PATH' resolved-import-paths.txt
python - <<'PY'
import re,hashlib
from pathlib import Path
s=Path('smoke.strict-type.log').read_text();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==2
for row in rows:assert {x.strip() for x in row.split(',')}<={'propext','Classical.choice','Quot.sound'}
assert 'restored_grid_of_actual_receiver_witnesses2039' in s and 'grid_of_actual_receiver_witnesses2039' in s
p=Path('RESTORE-SMOKE-ACCEPTED.sha256');assert not p.exists();paths=sorted(x for x in Path('.').rglob('*') if x.is_file());assert p not in paths
rows=[(hashlib.sha256(f.read_bytes()).hexdigest(),str(f)) for f in paths]
with p.open('x') as out:out.write(''.join(f'{h}  {n}\n' for h,n in rows))
assert all(hashlib.sha256(Path(n).read_bytes()).hexdigest()==h for h,n in rows)
print('DISTINCT DIRECTORY EXACT RESTORE SMOKE PASS; imported accepted generic proofs not recomputed, fixed base remains required, NOT full offline restore')
PY
