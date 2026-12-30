#!/bin/bash
# SOURCE ONLY: exact64 old Packet primitives + one generated recursor, no FA arithmetic rates.
# Run only with parent approved next slot; no broad original project imports.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/../.." && pwd)};D=$R/h3-dot-fa-graft2039;S=$D/generic-packet-core-source2039-v1;V=$R/h3-dot-integration-verified;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# -eq 1 && ! -e "$1" ]] || { echo 'usage: fresh W';exit 5; };W=$1;module=SelectedActualFA1335GenericPacketCore2039;audit=SelectedFA1335GenericPacketTypeAudit2039
F=$V/selected-finite-core-2039-v1;A=$V/selected-DP29-stage-A2039-v1;DB=$V/selected-DP29-stage-B2039-v1;DC=$V/selected-DP29-stage-C2039-v1
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;grep -Fx 'K_exit=0' selected-core.accepted-status.txt)
for s in A B C;do case "$s" in A) X=$A;;B) X=$DB;;C) X=$DC;;esac;(cd "$X";sha256sum -c "DP-STAGE-$s-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt);done
(cd "$S";sha256sum -c GENERIC-PACKET-SOURCE.sha256;sha256sum -c STAGE-SOURCE.sha256)
(cd "$R";sha256sum -c "$S/COMMON-INPUTS.sha256";sha256sum -c "$S/providers.relative.sha256")
[[ $(wc -l < "$S/expected-new.txt") -eq 64 && $(wc -l < "$S/generated-extras.txt") -eq 1 && $(wc -l < "$S/roots.txt") -eq 7 ]]
grep -Fx 'SelectedActualDP29Core2039' "$S/imports.txt";grep -Fx 'RectangularH3.Packet.QuotientSplit.rec' "$S/generated-extras.txt"
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo lock_busy_no_run;exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 7864320 ]] || { echo insufficient_mem_no_run;exit 5; };free=$(df -PB1 "$R" | awk 'NR==2{print $4}');[[ $free -ge 1614807040 ]] || { echo disk_floor_no_run;exit 5; }
mkdir "$W";W=$(cd "$W" && pwd)
cp "$D/BuildSelectedFA1335Diagnostic2039.lean" "$D/RawFA1335DPTerminalsIdentity2039-v2.lean" "$S/"*.lean "$S/"*.txt "$S/"*.sha256 "$S/"*.tsv "$S/stage-plan.json" "$W/"
awk -v root="$R" '{print root "/" substr($0,67)}' "$W/providers.relative.sha256" > "$W/providers.absolute.txt"
awk -F '\t' -v root="$R" 'BEGIN {OFS="\t"} {print $1,root "/" $2}' "$W/raw-original-terminal-map.relative.tsv" > "$W/raw-original-terminal-map.absolute.tsv"
printf 'mem_available_kib=%s\nlean_cap_mib=6000\nfree_disk_bytes=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$DC:$DB:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python "$C/run_monitored.py" 120 lean "${opts[@]}" --run BuildSelectedFA1335Diagnostic2039.lean "$module" "$W/roots.txt" "$W/providers.absolute.txt" "$W/imports.txt" "$D/FA1335-graft-external-candidates.txt" "$W/expected-new.txt" "$W/generated-extras.txt" > selected.strict.log 2>&1
s=$?;k=not_run;t=not_run;tk=not_run;raw=not_run
if [[ $s == 0 ]];then
 mem_k=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
 if [[ $mem_k -ge 7864320 ]];then python "$C/run_monitored.py" 90 leanchecker -v "$module" > selected.independent.kernel 2>&1;k=$?;else k=not_run_memory;fi
fi
if [[ $s == 0 && $k == 0 ]];then python "$C/run_monitored.py" 45 lean "${opts[@]}" -o "$audit.olean" "$audit.lean" > selected.type.log 2>&1;t=$?;fi
if [[ $s == 0 && $k == 0 && $t == 0 ]];then python "$C/run_monitored.py" 45 leanchecker -v "$audit" > selected.type.kernel 2>&1;tk=$?;fi
if [[ $s == 0 && $k == 0 && $t == 0 && $tk == 0 ]];then python "$C/run_monitored.py" 25 lean -j1 -M1536 --run RawFA1335DPTerminalsIdentity2039-v2.lean "$W/raw-original-terminal-map.absolute.tsv" "$W/$module.olean" > selected.raw-identity.log 2>&1;raw=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nexact_type_exit=%s\nexact_type_K_exit=%s\nraw_identity_exit=%s\n' "$s" "$k" "$t" "$tk" "$raw" > stage.status.txt;cat stage.status.txt;tail -20 selected.strict.log
if [[ -f selected.type.log ]];then tail -25 selected.type.log;fi
if [[ -f selected.raw-identity.log ]];then tail -8 selected.raw-identity.log;fi
[[ $s == 0 && $k == 0 && $t == 0 && $tk == 0 && $raw == 0 ]] || { echo 'STAGE STOPPED; preserve exact proof/diagnosis, no retry';exit 6; }
grep -Fx "replaying $module" selected.independent.kernel;grep -Fx "replaying $audit" selected.type.kernel;grep -Fx $'COMPARE_TOTAL\t64\tmismatches=0' selected.raw-identity.log
python - <<'PY'
import re
from pathlib import Path
s=Path('selected.type.log').read_text();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==7
for row in rows:assert {x.strip() for x in row.split(',')}<={'propext','Classical.choice','Quot.sound'}
log=Path('selected.strict.log').read_text();assert 'STAGE EXACT POSTCHECK expected=64 generated_extras=1' in log
print('EXACT ORIGINAL GENERIC 64 + 1 GENERATED REC, TYPE/K AND INDEPENDENT RAW64 IDENTITY PASS; no grid closure')
PY
sha256sum *.lean *.olean selected.* stage.status.txt resource-gate.txt stage-plan.json *.txt *.tsv *.sha256 | sort -u > FA1335-GENERIC-PACKET-ACCEPTED.sha256
! grep -F 'FA1335-GENERIC-PACKET-ACCEPTED.sha256' FA1335-GENERIC-PACKET-ACCEPTED.sha256
