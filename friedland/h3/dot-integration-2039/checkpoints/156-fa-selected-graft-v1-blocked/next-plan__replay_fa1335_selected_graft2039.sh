#!/bin/bash
# SOURCE ONLY until explicit parent approval AFTER separate actual preflight.
# Exact accepted FA proof value/dependencies; no original FA root import, no numeric reproof.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
D=$R/h3-dot-fa-graft2039;V=$R/h3-dot-integration-verified;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# -eq 4 && ! -e "$1" && "$4" =~ ^[0-9]+$ && "$4" -ge 60 && "$4" -le 300 ]] || { echo 'usage: fresh workdir accepted-actual-preflight-dir exact-preflight-manifest-sha approved-seconds-60..300';exit 5; }
W=$1;PF=$(cd "$2" && pwd);PF_SHA=$3;seconds=$4
F=$V/selected-finite-core-2039-v1;A=$V/selected-DP29-stage-A2039-v1;DB=$V/selected-DP29-stage-B2039-v1;DC=$V/selected-DP29-stage-C2039-v1
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;grep -Fx 'K_exit=0' selected-core.accepted-status.txt)
for s in A B C;do case "$s" in A) X=$A;;B) X=$DB;;C) X=$DC;;esac;(cd "$X";sha256sum -c "DP-STAGE-$s-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt);done
(cd "$PF";printf '%s  FA1335-ACTUAL-BASE-PREFLIGHT-ACCEPTED.sha256\n' "$PF_SHA" | sha256sum -c -;sha256sum -c FA1335-ACTUAL-BASE-PREFLIGHT-ACCEPTED.sha256 >/dev/null;grep -Fx 'preflight_exit=0' status.txt;grep -Fx 'ACTUAL_IMPORTED_PREFLIGHT_PASS; NO_REPLAY' actual-base-preflight.log;grep -Fx $'EXTERNAL_ACTUAL\ttotal=1050\tpresent=1050\tmissing=0' actual-base-preflight.log;grep -Fx $'NEW_ACTUAL_ABSENT\ttotal=773\tabsent=773\talready=0' actual-base-preflight.log;grep -Fx $'BASE_ACTUAL\ttotal=14\tpresent=14\tmissing=0' actual-base-preflight.log)
(cd "$D";sha256sum -c FA1335-GRAFT-RAW-FINAL.sha256 >/dev/null;sha256sum -c FA1335-GRAFT-REPLAY-SOURCE.sha256)
(cd "$R";sha256sum -c "$D/FA1335-graft-selected-providers.relative.sha256" >/dev/null)
# This builder is byte-identical to the already used accepted checkedAdd staged replay source.
cmp "$D/BuildSelectedFA1335Grid2039.lean" "$A/BuildSelectedDP29Stage2039.lean"
mkdir "$W";W=$(cd "$W" && pwd)
cp "$D/BuildSelectedFA1335Grid2039.lean" "$D/SelectedFA1335GridTypeAudit2039.lean" "$D/FA1335-GRAFT-REPLAY-SOURCE.sha256" "$D/FA1335-GRAFT-RAW-FINAL.sha256" "$W/"
printf '%s  %s\n' "$PF_SHA" "${PF#$R/}/FA1335-ACTUAL-BASE-PREFLIGHT-ACCEPTED.sha256" > "$W/accepted-preflight.relative.sha256"
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo lock_busy_no_run;exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 6815744 ]] || { echo insufficient_mem_no_run;exit 5; }
free=$(df -PB1 "$R" | awk 'NR==2{print $4}');[[ $free -ge 1610612736 ]] || { echo disk_floor_no_run;exit 5; }
printf 'mem_available_kib=%s\nlean_cap_mib=4800\nfree_disk_bytes=%s\napproved_replay_seconds=%s\n' "$mem" "$free" "$seconds" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$DC:$DB:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4800 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python "$C/run_monitored.py" "$seconds" lean "${opts[@]}" --run BuildSelectedFA1335Grid2039.lean SelectedActualFA1335Grid2039 "$D/FA1335-graft-roots.txt" "$D/FA1335-graft-selected-providers.absolute.txt" "$D/FA1335-graft-imports.txt" "$D/FA1335-graft-external-candidates.txt" "$D/FA1335-graft-selected-names.txt" "$D/FA1335-graft-generated-extras.txt" > selected.strict.log 2>&1
s=$?;k=not_run;t=not_run;tk=not_run
if [[ $s == 0 ]];then python "$C/run_monitored.py" 120 leanchecker -v SelectedActualFA1335Grid2039 > selected.independent.kernel 2>&1;k=$?;fi
if [[ $s == 0 && $k == 0 ]];then python "$C/run_monitored.py" 45 lean "${opts[@]}" -o SelectedFA1335GridTypeAudit2039.olean SelectedFA1335GridTypeAudit2039.lean > selected.type.log 2>&1;t=$?;fi
if [[ $s == 0 && $k == 0 && $t == 0 ]];then python "$C/run_monitored.py" 45 leanchecker -v SelectedFA1335GridTypeAudit2039 > selected.type.kernel 2>&1;tk=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nexact_type_exit=%s\nexact_type_K_exit=%s\n' "$s" "$k" "$t" "$tk" > stage.status.txt;cat stage.status.txt;tail -25 selected.strict.log
if [[ -f selected.type.log ]];then cat selected.type.log;fi
[[ $s == 0 && $k == 0 && $t == 0 && $tk == 0 ]] || exit 6
grep -Fx 'replaying SelectedActualFA1335Grid2039' selected.independent.kernel;grep -Fx 'replaying SelectedFA1335GridTypeAudit2039' selected.type.kernel
python3 - <<'PY'
import re
s=open('selected.type.log').read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);assert len(rows)==1 and {x.strip() for x in rows[0].split(',')}=={'propext','Classical.choice','Quot.sound'}
log=open('selected.strict.log').read();assert 'STAGE EXACT POSTCHECK expected=771 generated_extras=2' in log and 'GridSpan' in s
print('EXACT GRAFT AND TYPE STD3 PASS; no numerical proof replay beyond checked literal declaration transfer')
PY
sha256sum *.lean *.olean selected.* stage.status.txt resource-gate.txt accepted-preflight.relative.sha256 FA1335-GRAFT-REPLAY-SOURCE.sha256 FA1335-GRAFT-RAW-FINAL.sha256 > FA1335-SELECTED-GRAFT-ACCEPTED.sha256
