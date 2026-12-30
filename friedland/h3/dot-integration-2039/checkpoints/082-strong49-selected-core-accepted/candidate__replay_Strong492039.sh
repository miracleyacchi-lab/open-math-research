#!/bin/bash
# Source-only future exact selection. Do NOT invoke until root explicitly
# authorizes this replay after active geometry and coverage priority slots.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
C=$R/h3-dot-integration-candidates
F=$R/h3-dot-integration-verified/selected-finite-core-2039-v1
A=$R/h3-dot-integration-verified/selected-DP29-stage-A2039-v1
B=$R/h3-dot-integration-verified/selected-DP29-stage-B2039-v1
D=$R/h3-dot-integration-verified/selected-DP29-stage-C2039-v1
[[ $# -eq 1 && ! -e "$1" ]] || { echo 'need fresh workdir';exit 5; }
W=$1
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected-core.accepted-status.txt;grep -Fx 'K_exit=0' selected-core.accepted-status.txt)
for n in A B C;do
 dir=$R/h3-dot-integration-verified/selected-DP29-stage-${n}2039-v1
 (cd "$dir";sha256sum -c "DP-STAGE-$n-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt)
done
mkdir "$W"; W=$(cd "$W" && pwd)
cp "$C"/{BuildSelectedStrong492039,SelectedStrong49TypeAudit2039,FiniteStrong49FromPeak2039V2,FiniteStrong49FromPeakTypeAudit2039}.lean "$W/"
cp "$C"/{selected-strong49-roots.txt,selected-strong49-v7-providers-seal.tsv,selected-strong49-v7-selected-names.txt,selected-strong49-v7-external-names.txt,selected-strong49-v7-base-names.txt,selected-strong49-v7-dag.log} "$W/"
printf 'SelectedActualDP29Core2039\n' > "$W/import-DP.txt"
R="$R" W="$W" python3 - <<'PY'
import csv,hashlib,os
from pathlib import Path
R=Path(os.environ['R']);W=Path(os.environ['W']);rows=list(csv.DictReader((W/'selected-strong49-v7-providers-seal.tsv').open(),delimiter='\t'));assert len(rows)==65
with (W/'providers.txt').open('x') as o,(W/'provider-sha-recheck.log').open('x') as g:
 for a in rows:
  p=R/a['path']
  assert p.stat().st_size==int(a['bytes']) and hashlib.sha256(p.read_bytes()).hexdigest()==a['sha256'],str(p)
  o.write(str(p)+'\n');g.write(a['path']+' SHA bytes and original pinned lineage PASS\n')
PY
exec 9>"$R/h3-dot-lean.lock"
flock -n 9 || { echo 'Lock unavailable: no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 5767168 ]] || { echo "Insufficient memory $mem; no attempt";exit 5; }
cap=4000
[[ $mem -lt 6710887 ]] || cap=4500
[[ $mem -lt 6815744 ]] || cap=4800
printf 'mem_available_kib=%s\nlean_cap_mib=%s\n' "$mem" "$cap" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python3 "$C/run_monitored.py" 600 lean "${opts[@]}" --run BuildSelectedStrong492039.lean SelectedActualStrong49Core2039 selected-strong49-roots.txt providers.txt import-DP.txt selected-strong49-v7-external-names.txt selected-strong49-v7-selected-names.txt > selected.strict.log 2>&1
strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
if [[ $strict == 0 ]];then python3 "$C/run_monitored.py" 400 leanchecker -v SelectedActualStrong49Core2039 > selected.independent.kernel 2>&1;kernel=$?;fi
if [[ $kernel == 0 ]];then python3 "$C/run_monitored.py" 90 lean "${opts[@]}" -o SelectedStrong49TypeAudit2039.olean SelectedStrong49TypeAudit2039.lean > selected.import-audit.log 2>&1;audit=$?;fi
if [[ $audit == 0 ]];then python3 "$C/run_monitored.py" 90 leanchecker -v SelectedStrong49TypeAudit2039 > selected.import-audit.kernel 2>&1;kaudit=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$kaudit" > selected.status.txt
cat selected.status.txt;grep -m1 '^EXTERNAL NAME PREFLIGHT' selected.strict.log||true;tail -8 selected.strict.log
[[ $strict == 0 && $kernel == 0 && $audit == 0 && $kaudit == 0 ]] || exit 6
grep -Fx 'EXTERNAL NAME PREFLIGHT total=1724 present=1724 missing=0' selected.strict.log
grep -Fx 'EXACT EXPECTED CHOSEN SET 569' selected.strict.log
grep -Fx 'replaying SelectedActualStrong49Core2039' selected.independent.kernel
grep -Fx 'replaying SelectedStrong49TypeAudit2039' selected.import-audit.kernel
python3 - <<'PY'
import re
s=open('selected.import-audit.log').read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
assert len(rows)+none==4
for row in rows:assert not {x.strip() for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
print('Strong49 original root axioms PASS',len(rows)+none)
PY
sha256sum BuildSelectedStrong492039.lean SelectedActualStrong49Core2039.olean SelectedStrong49TypeAudit2039.{lean,olean} selected.* selected-strong49-*.txt selected-strong49-v7-{providers-seal.tsv,dag.log} import-DP.txt providers.txt provider-sha-recheck.log resource-gate.txt > STRONG49-SELECTED-ACCEPTED.sha256
set +e
python3 "$C/run_monitored.py" 90 lean "${opts[@]}" -o FiniteStrong49FromPeak2039V2.olean FiniteStrong49FromPeak2039V2.lean > wrapper.strict.log 2>&1
strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
if [[ $strict == 0 ]];then python3 "$C/run_monitored.py" 90 leanchecker -v FiniteStrong49FromPeak2039V2 > wrapper.independent.kernel 2>&1;kernel=$?;fi
if [[ $kernel == 0 ]];then python3 "$C/run_monitored.py" 90 lean "${opts[@]}" -o FiniteStrong49FromPeakTypeAudit2039.olean FiniteStrong49FromPeakTypeAudit2039.lean > wrapper.type.log 2>&1;audit=$?;fi
if [[ $audit == 0 ]];then python3 "$C/run_monitored.py" 90 leanchecker -v FiniteStrong49FromPeakTypeAudit2039 > wrapper.type.kernel 2>&1;kaudit=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$kaudit" > wrapper.status.txt
cat wrapper.status.txt;tail -8 wrapper.strict.log
[[ $strict == 0 && $kernel == 0 && $audit == 0 && $kaudit == 0 ]] || exit 6
grep -Fx 'replaying FiniteStrong49FromPeak2039V2' wrapper.independent.kernel
grep -Fx 'replaying FiniteStrong49FromPeakTypeAudit2039' wrapper.type.kernel
python3 - <<'PY'
import re
for p in ['wrapper.strict.log','wrapper.type.log']:
 s=open(p).read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==1
 for row in rows:assert not {x.strip() for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
 print(p,'AXIOMS PASS')
PY
sha256sum FiniteStrong49FromPeak2039V2.{lean,olean} FiniteStrong49FromPeakTypeAudit2039.{lean,olean} wrapper.* > STRONG49-WRAPPER-ACCEPTED.sha256
