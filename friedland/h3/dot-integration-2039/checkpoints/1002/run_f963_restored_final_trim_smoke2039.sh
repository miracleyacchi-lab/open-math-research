#!/bin/bash
set -euo pipefail
SRC=$(cd "$(dirname "$0")" && pwd)
[[ $# -eq 2 && ${H3_F963_RESTORED_SMOKE_PARENT_APPROVAL:-} == yes ]] || exit 5
R=$(cd "$1"&&pwd); REST=$(cd "$2"&&pwd)
[[ "$REST" == "$R/"* && ! -e "$REST/smoke" && ! -e "$REST/fb-existing-base-shadow" ]] || exit 5
PLAN="$SRC/RESTORE-OBJECTS.json"
test "$(sha256sum "$PLAN"|cut -d' ' -f1)" = 7656818e8af3d986b94d6aad851cfc57d3d263246366d2c368d54e978a3f8862
grep -Fx '7656818e8af3d986b94d6aad851cfc57d3d263246366d2c368d54e978a3f8862' "$REST/RESTORE-PLAN.sha256"
(cd "$SRC";sha256sum -c SOURCE.sha256 >/dev/null)
(cd "$REST";sha256sum -c RESTORED-OBJECTS.sha256 >/dev/null)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable; no smoke';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);disk=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 6500000 && $disk -ge 1734764134 ]] || { echo "Resource gate mem=$mem disk=$disk";exit 5; }
mkdir "$REST/smoke"; LOG="$REST/smoke"
printf 'mem_available_kib=%s\ndisk_available_bytes=%s\ncap_mib=4000\nprior_R219_replayed=0\n' "$mem" "$disk" > "$LOG/resource-gate.txt"
# Source exact old accepted loader (only SHA/status checks and env); no original compile or Lean call.
source "$SRC/verified-base-path.sh" "$R" > "$LOG/base-path-check.log" 2>&1
export LEAN_PATH=$(python3 "$SRC/make_f963_import_overlay2039.py" "$R" "$REST" "$PLAN") MIMALLOC_PURGE_DELAY=0
printf '%s\n' "$LEAN_PATH" > "$LOG/effective-lean-path.txt"
cp "$SRC/RestoredF963CurrentTrimSmoke2039.lean" "$LOG/"
cd "$LOG";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
MON="$R/h3-dot-integration-candidates/run_monitored.py"
strict=not_run;joint=not_run;predecessor=not_run;rootK=not_run;smokeK=not_run
set +e
python3 "$MON" 65 lean "${opts[@]}" -o RestoredF963CurrentTrimSmoke2039.olean RestoredF963CurrentTrimSmoke2039.lean > smoke.strict.log 2>&1;strict=$?
if [[ $strict == 0 ]];then python3 "$MON" 65 leanchecker -v SelectedActualFAR192R207Stage0012039 > joint.kernel.log 2>&1;joint=$?;fi
if [[ $joint == 0 ]];then python3 "$MON" 65 leanchecker -v FA1322FB124125FinalTrim2039 > predecessor.kernel.log 2>&1;predecessor=$?;fi
if [[ $predecessor == 0 ]];then python3 "$MON" 65 leanchecker -v FA13211322FB124125FinalTrim2039 > final.kernel.log 2>&1;rootK=$?;fi
if [[ $rootK == 0 ]];then python3 "$MON" 65 leanchecker -v RestoredF963CurrentTrimSmoke2039 > smoke.kernel.log 2>&1;smokeK=$?;fi
set -e
printf 'strict_exit=%s\njoint_K_exit=%s\npredecessor_K_exit=%s\nfinal_K_exit=%s\nsmoke_K_exit=%s\n' "$strict" "$joint" "$predecessor" "$rootK" "$smokeK" > status.txt
cat status.txt
if [[ $strict != 0 || $joint != 0 || $predecessor != 0 || $rootK != 0 || $smokeK != 0 ]];then sha256sum *.log status.txt resource-gate.txt > SMOKE-FAILED.sha256;exit 6;fi
for x in 'joint SelectedActualFAR192R207Stage0012039' 'predecessor FA1322FB124125FinalTrim2039' 'final FA13211322FB124125FinalTrim2039' 'smoke RestoredF963CurrentTrimSmoke2039';do
 read -r l m <<< "$x";grep -Fx "replaying $m" "$l.kernel.log"
done
python3 - <<'PYAX'
import re
s=open('smoke.strict.log').read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==4,(len(rows),none)
for row in rows:
 names={re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in row.split(',') if x.strip()};assert not names-{'propext','Classical.choice','Quot.sound'},names
print('Exact propositions and standard3 checked, partial restore only.')
PYAX
sha256sum *.log *.txt *.lean *.olean ../RESTORE-FIRST-RESOLUTION.json ../RESTORED-OBJECTS.sha256 ../RESTORE-PLAN.sha256 > F963-PARTIAL-RESTORE-SMOKE-ACCEPTED.sha256
