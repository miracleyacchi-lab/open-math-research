#!/bin/bash
# SOURCE ONLY; parent explicit approval and exclusive shared lock mandatory.
# Never run as proof of geometry: roots are prior actual bank-free interfaces.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
F=$R/h3-dot-integration-verified/selected-finite-core-2039-v1
A=$R/h3-dot-integration-verified/selected-DP29-stage-A2039-v1
B=$R/h3-dot-integration-verified/selected-DP29-stage-B2039-v1
D=$R/h3-dot-integration-verified/selected-DP29-stage-C2039-v1
S=$R/h3-dot-integration-verified/strong49-selected-2039-v1
[[ $# -eq 1 && ! -e "$1" ]] || { echo 'need fresh workdir';exit 5; }
[[ ${H3_FLEXIBLE_EXPLICIT_PARENT_APPROVAL:-} == yes ]] || { echo 'need explicit parent authorization';exit 5; }
W=$1
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected-core.accepted-status.txt;grep -Fx 'K_exit=0' selected-core.accepted-status.txt)
for n in A B C;do
 dir=$R/h3-dot-integration-verified/selected-DP29-stage-${n}2039-v1
 (cd "$dir";sha256sum -c "DP-STAGE-$n-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt)
done
(cd "$S";sha256sum -c STRONG49-SELECTED-ACCEPTED.sha256 >/dev/null; grep -Fx 'strict_exit=0' selected.status.txt;grep -Fx 'K_exit=0' selected.status.txt;grep -Fx 'import_audit_exit=0' selected.status.txt;grep -Fx 'import_audit_K_exit=0' selected.status.txt)
mkdir "$W";W=$(cd "$W" && pwd)
cp "$P"/{BuildSelectedFlexibleV4V2_2039,SelectedFlexibleV4TypeAuditV2_2039}.lean "$W/"
cp "$P"/{selected-flexible-v4-v4-roots.txt,selected-flexible-v4-v4-providers-seal.tsv,selected-flexible-v4-v4-selected-names.txt,selected-flexible-v4-v4-external-names.txt,selected-flexible-v4-v4-base-names.txt} "$W/"
printf 'SelectedActualStrong49Core2039\n' > "$W/import-core.txt"
R="$R" W="$W" python3 - <<'PY'
import csv,hashlib,os
from pathlib import Path
R=Path(os.environ['R']);W=Path(os.environ['W']);rows=list(csv.DictReader((W/'selected-flexible-v4-v4-providers-seal.tsv').open(),delimiter='\t'));assert len(rows)==12
with (W/'providers.txt').open('x') as o,(W/'provider-sha-recheck.log').open('x') as g:
 for a in rows:
  p=R/a['path'];assert p.stat().st_size==int(a['bytes']) and hashlib.sha256(p.read_bytes()).hexdigest()==a['sha256'],str(p)
  o.write(str(p)+'\n');g.write(a['path']+' SHA bytes and original pinned lineage PASS\n')
PY
exec 9>"$R/h3-dot-lean.lock"
flock -n 9 || { echo 'Lock unavailable: no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 5767168 ]] || { echo "Insufficient memory $mem; no attempt";exit 5; }
cap=4000
[[ $mem -lt 6710887 ]] || cap=4500
[[ $mem -lt 6815744 ]] || cap=4800
avail=$(df --output=avail -B1 "$R" | tail -1|tr -d ' ')
[[ $avail -ge 1717986919 ]] || { echo "Disk below approved 1.6GiB pre-start gate $avail";exit 5; }
# Prior selected Strong49 569 declarations wrote ~30MB object, this core has
# 219 fresh declarations. Reserve 64MiB for object+logs+delta archive and
# fail closed if launch disk cannot leave the required 1.5GiB custody margin.
[[ $((avail-67108864)) -ge 1610612736 ]] || { echo "Projected disk below 1.5GiB";exit 5; }
printf 'mem_available_kib=%s\nlean_cap_mib=%s\ndisk_available_bytes=%s\n' "$mem" "$cap" "$avail" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$S:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python3 "$P/run_monitored.py" 300 lean "${opts[@]}" --run BuildSelectedFlexibleV4V2_2039.lean SelectedActualFlexibleV4Core2039 selected-flexible-v4-v4-roots.txt providers.txt import-core.txt selected-flexible-v4-v4-external-names.txt selected-flexible-v4-v4-selected-names.txt > selected.strict.log 2>&1
strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
if [[ $strict == 0 ]];then python3 "$P/run_monitored.py" 180 leanchecker -v SelectedActualFlexibleV4Core2039 > selected.independent.kernel 2>&1;kernel=$?;fi
if [[ $kernel == 0 ]];then python3 "$P/run_monitored.py" 90 lean "${opts[@]}" -o SelectedFlexibleV4TypeAuditV2_2039.olean SelectedFlexibleV4TypeAuditV2_2039.lean > selected.import-audit.log 2>&1;audit=$?;fi
if [[ $audit == 0 ]];then python3 "$P/run_monitored.py" 90 leanchecker -v SelectedFlexibleV4TypeAuditV2_2039 > selected.import-audit.kernel 2>&1;kaudit=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$kaudit" > selected.status.txt
cat selected.status.txt;grep -m1 '^EXTERNAL NAME PREFLIGHT' selected.strict.log||true;tail -8 selected.strict.log
[[ $strict == 0 && $kernel == 0 && $audit == 0 && $kaudit == 0 ]] || exit 6
grep -Fx 'EXTERNAL NAME PREFLIGHT total=1185 present=1185 missing=0' selected.strict.log
grep -Fx 'EXACT IMPORTED ALIAS Matrix.col.eq_1 LEVELS true TYPE true VALUE true' selected.strict.log
grep -Fx 'EXACT EXPECTED CHOSEN SET 218' selected.strict.log
grep -Fx 'EXACT NORMALIZED CHOSEN SET 218' selected.strict.log
grep -Fx 'replaying SelectedActualFlexibleV4Core2039' selected.independent.kernel
grep -Fx 'replaying SelectedFlexibleV4TypeAuditV2_2039' selected.import-audit.kernel
python3 - <<'PY'
import re
s=open('selected.import-audit.log').read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
assert len(rows)+none==32
for row in rows:assert not {x.strip() for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
print('Flexible V4 original root axioms PASS',len(rows)+none)
PY
sha256sum BuildSelectedFlexibleV4V2_2039.lean SelectedActualFlexibleV4Core2039.olean SelectedFlexibleV4TypeAuditV2_2039.{lean,olean} selected.* selected-flexible-v4-*.txt selected-flexible-v4-v4-providers-seal.tsv import-core.txt providers.txt provider-sha-recheck.log resource-gate.txt > FLEXIBLE-V4-SELECTED-ACCEPTED.sha256
