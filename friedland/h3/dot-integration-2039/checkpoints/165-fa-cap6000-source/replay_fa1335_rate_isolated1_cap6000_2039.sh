#!/bin/bash
# SOURCE ONLY changed isolated rate proof cap6000 AFTER actual cap4800 excessiveMemory.
# Same exact raw theorem/proof, same accepted support, no other declaration replay.
# Parent explicitly orders slot; ≥7.5 GiB available before strict and K.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
D=$R/h3-dot-fa-graft2039;V=$R/h3-dot-integration-verified;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# -eq 1 && ! -e "$1" ]] || { echo 'usage: fresh workdir';exit 5; }; W=$1
PF=$D/actual-base-preflight-v1;F=$V/selected-finite-core-2039-v1;A=$V/selected-DP29-stage-A2039-v1;DB=$V/selected-DP29-stage-B2039-v1;DC=$V/selected-DP29-stage-C2039-v1;FAIL=$V/fa1335-selected-graft-2039-v1;SUP=$V/fa1335-rate-support57-2039-v1;ISOFAIL=$V/fa1335-rate-isolated1-2039-v1
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;grep -Fx 'K_exit=0' selected-core.accepted-status.txt)
for s in A B C;do case "$s" in A) X=$A;;B) X=$DB;;C) X=$DC;;esac;(cd "$X";sha256sum -c "DP-STAGE-$s-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt);done
(cd "$PF";printf '%s  FA1335-ACTUAL-BASE-PREFLIGHT-ACCEPTED.sha256\n' 'a0e084f75b9d3b4f916e9ff0ad2a34a6f6492d703621deb5deb8cb623f9293e7' | sha256sum -c -;sha256sum -c FA1335-ACTUAL-BASE-PREFLIGHT-ACCEPTED.sha256 >/dev/null;grep -Fx 'preflight_exit=0' status.txt;grep -Fx 'ACTUAL_IMPORTED_PREFLIGHT_PASS; NO_REPLAY' actual-base-preflight.log)
(cd "$FAIL";printf '%s  selected.strict.log\n' '2c23ccac5ffa9301bbdf9f69958274db03607751e045c5882c839cbfbeb1fb73' | sha256sum -c -;grep -Fx 'strict_exit=1' stage.status.txt;grep -Fx 'K_exit=not_run' stage.status.txt)
(cd "$SUP";printf '%s  FA1335-SUPPORT57-ACCEPTED.sha256\n' '1d2b632d9d579a1c5b3fc4e86efb6c03542442161132f11957d2bd68966c3501' | sha256sum -c -;sha256sum -c FA1335-SUPPORT57-ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'exact_type_exit=0' stage.status.txt;grep -Fx 'exact_type_K_exit=0' stage.status.txt)
(cd "$ISOFAIL";printf '%s  selected.strict.log\n' 'fe7f64fe91b430da6c8f4879ea9c107a3b13f53e10381b9f3a8fbb38d6c0995e' | sha256sum -c -;grep -Fx 'strict_exit=1' stage.status.txt;grep -Fx 'K_exit=not_run' stage.status.txt;grep -F 'uncaught exception: kernel exception ctorIdx=14: [RectangularH3.FAActual13352039.rateChunk240._proof_1_1] excessiveMemory' selected.strict.log)
(cd "$D";sha256sum -c FA1335-ISOLATED1-CAP6000-SOURCE.sha256)
(cd "$R";sha256sum -c "$D/FA1335-diagnostic-isolated-providers.relative.sha256" >/dev/null)
[[ $(wc -l < "$D/FA1335-diagnostic-isolated-expected-new.txt") -eq 1 && ! -s "$D/FA1335-diagnostic-isolated-generated-extras.txt" ]]
grep -Fx 'RectangularH3.FAActual13352039.rateChunk240._proof_1_1' "$D/FA1335-diagnostic-isolated-expected-new.txt"
mkdir "$W";W=$(cd "$W" && pwd)
cp "$D/BuildSelectedFA1335Diagnostic2039.lean" "$D/SelectedFA1335RateChunk240IsolatedTypeAudit2039.lean" "$D/FA1335-ISOLATED1-CAP6000-SOURCE.sha256" "$W/"
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo lock_busy_no_run;exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 7864320 ]] || { echo insufficient_mem_no_run;exit 5; }
free=$(df -PB1 "$R" | awk 'NR==2{print $4}');[[ $free -ge 1610612736 ]] || { echo disk_floor_no_run;exit 5; }
printf 'mem_available_kib=%s\nlean_cap_mib=6000\nfree_disk_bytes=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$SUP:$DC:$DB:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python "$C/run_monitored.py" 90 lean "${opts[@]}" --run BuildSelectedFA1335Diagnostic2039.lean SelectedActualFA1335RateChunk240Isolated2039 "$D/FA1335-diagnostic-isolated-roots.txt" "$D/FA1335-diagnostic-isolated-providers.absolute.txt" "$D/FA1335-diagnostic-isolated-imports.txt" "$D/FA1335-graft-external-candidates.txt" "$D/FA1335-diagnostic-isolated-expected-new.txt" "$D/FA1335-diagnostic-isolated-generated-extras.txt" > selected.strict.log 2>&1
s=$?;k=not_run;t=not_run;tk=not_run
if [[ $s == 0 ]];then
 mem_k=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
 if [[ $mem_k -ge 7864320 ]];then python "$C/run_monitored.py" 60 leanchecker -v SelectedActualFA1335RateChunk240Isolated2039 > selected.independent.kernel 2>&1;k=$?;else k=not_run_memory;fi
fi
if [[ $s == 0 && $k == 0 ]];then python "$C/run_monitored.py" 35 lean "${opts[@]}" -o SelectedFA1335RateChunk240IsolatedTypeAudit2039.olean SelectedFA1335RateChunk240IsolatedTypeAudit2039.lean > selected.type.log 2>&1;t=$?;fi
if [[ $s == 0 && $k == 0 && $t == 0 ]];then python "$C/run_monitored.py" 35 leanchecker -v SelectedFA1335RateChunk240IsolatedTypeAudit2039 > selected.type.kernel 2>&1;tk=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nexact_type_exit=%s\nexact_type_K_exit=%s\n' "$s" "$k" "$t" "$tk" > stage.status.txt;cat stage.status.txt;tail -20 selected.strict.log
if [[ -f selected.type.log ]];then cat selected.type.log;fi
[[ $s == 0 && $k == 0 && $t == 0 && $tk == 0 ]] || exit 6
grep -Fx 'replaying SelectedActualFA1335RateChunk240Isolated2039' selected.independent.kernel;grep -Fx 'replaying SelectedFA1335RateChunk240IsolatedTypeAudit2039' selected.type.kernel
python3 - <<'PY'
import re
s=open('selected.type.log').read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==1
for row in rows:assert {x.strip() for x in row.split(',')}<={'propext','Classical.choice','Quot.sound'}
log=open('selected.strict.log').read();assert 'STAGE EXACT POSTCHECK expected=1 generated_extras=0' in log and 'rateChunk240._proof_1_1' in s
print('EXACT ISOLATED1 ORIGINAL PROOF AND TYPE AXIOM PASS; no remaining grid proof replay')
PY
sha256sum *.lean *.olean selected.* stage.status.txt resource-gate.txt FA1335-ISOLATED1-CAP6000-SOURCE.sha256 > FA1335-ISOLATED1-CAP6000-ACCEPTED.sha256
