#!/bin/bash
# SOURCE ONLY until explicit parent slot. No actual H3 project import.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
[[ $# -eq 1 && ! -e "$1" ]] || { echo 'need fresh workdir';exit 5; }
[[ ${H3_QR_TERMINAL_SUM_PARENT_APPROVAL:-} == yes ]] || { echo 'need parent slot approval';exit 5; }
W=$1
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'lock unavailable';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 4718592 ]] || { echo "RAM too low $mem";exit 5; }
cap=3000
avail=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $avail -ge 1717986919 ]] || { echo "disk <1.6GiB $avail";exit 5; }
mkdir "$W";W=$(cd "$W" && pwd)
n=QRActualTerminalOverlapSumV3_2039
cp "$P"/"$n".lean "$P"/"${n}Type".lean "$W/"
printf 'mem_available_kib=%s\nlean_cap_mib=%s\ndisk_available_bytes=%s\n' "$mem" "$cap" "$avail" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "$n.olean" "$n.lean" > strict.log 2>&1
strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
if [[ $strict == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "$n" > independent.kernel 2>&1;kernel=$?;fi
if [[ $kernel == 0 ]];then python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "${n}Type.olean" "${n}Type.lean" > type.log 2>&1;audit=$?;fi
if [[ $audit == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "${n}Type" > type.kernel 2>&1;kaudit=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$kaudit" > status.txt
cat status.txt;tail -10 strict.log
if [[ $strict != 0 || $kernel != 0 || $audit != 0 || $kaudit != 0 ]];then
 sha256sum ./* > TERMINAL-SUM-FAILED.sha256;exit 6
fi
grep -Fx "replaying $n" independent.kernel
grep -Fx "replaying ${n}Type" type.kernel
python3 - <<'PY'
import re
for p in ['strict.log','type.log']:
 s=open(p).read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 assert len(rows)+none==5
 for row in rows:assert not {x.strip() for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
 print(p,'AXIOMS PASS',len(rows)+none)
PY
sha256sum "$n".{lean,olean} "${n}Type".{lean,olean} strict.log independent.kernel type.log type.kernel status.txt resource-gate.txt > TERMINAL-SUM-ACCEPTED.sha256

