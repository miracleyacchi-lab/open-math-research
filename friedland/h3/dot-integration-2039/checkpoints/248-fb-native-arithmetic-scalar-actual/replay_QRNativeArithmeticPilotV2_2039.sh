#!/bin/bash
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
C=$R/h3-dot-fa-window
D=$R/h3-dot-parent-restores/H3_V24_Direct1146
W=$R/h3-dot-integration-verified/qr-native-arithmetic-2039-v1
[[ ${H3_QR_NATIVE_ARITH_PILOT_PARENT_APPROVAL:-} == yes ]] || exit 5
cd "$W"
sha256sum -c QRNativeCycleSummedArithmeticV3_2039.ACCEPTED.sha256 >/dev/null
[[ ! -e QRNativeSummedArithmeticPilotV2_2039.olean && ! -e QRNativeSummedArithmeticPilotV2_2039.strict.log ]] || exit 5
cmp "$P/QRNativeSummedArithmeticPilotV2_2039.lean" QRNativeSummedArithmeticPilotV2_2039.lean
cmp "$P/QRNativeSummedArithmeticPilotV2_2039Type.lean" QRNativeSummedArithmeticPilotV2_2039Type.lean
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);avail=$(df --output=avail -B1 "$R" | tail -1|tr -d ' ')
[[ $mem -ge 5767168 && $avail -ge 1717986919 ]] || exit 5
cap=3350
printf 'mem_available_kib=%s\nlean_cap_mib=%s\ndisk_available_bytes=%s\n' "$mem" "$cap" "$avail" > pilot-resource-gate.txt
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$C:$D/objects:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
n=QRNativeSummedArithmeticPilotV2_2039
set +e
python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "$n.olean" "$n.lean" > "$n.strict.log" 2>&1
strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
if [[ $strict == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "$n" > "$n.kernel.log" 2>&1;kernel=$?;fi
if [[ $kernel == 0 ]];then python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "${n}Type.olean" "${n}Type.lean" > "$n.type.log" 2>&1;audit=$?;fi
if [[ $audit == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "${n}Type" > "$n.type.kernel.log" 2>&1;kaudit=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$kaudit" > "$n.status.txt"
cat "$n.status.txt";tail -20 "$n.strict.log"
if [[ $strict != 0 || $kernel != 0 || $audit != 0 || $kaudit != 0 ]];then
    sha256sum "$n".* "${n}Type".* > "$n.FAILED.sha256";exit 6
fi
grep -Fx "replaying $n" "$n.kernel.log"
grep -Fx "replaying ${n}Type" "$n.type.kernel.log"
N="$n" python3 - <<'PY'
import re,os
alias={'Classical.choice.{u}':'Classical.choice','Quot.sound.{u}':'Quot.sound'}
for suf in ['strict.log','type.log']:
 s=open(os.environ['N']+'.'+suf).read()
 rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 assert len(rows)+none==2
 for row in rows:
  raw=[x.strip() for x in row.split(',') if x.strip()];norm=[alias.get(x,x) for x in raw]
  assert not set(norm)-{'propext','Classical.choice','Quot.sound'},raw
 print(os.environ['N'],suf,'AXIOMS EXACT PASS',len(rows)+none)
PY
sha256sum "$n".* "${n}Type".* pilot-resource-gate.txt > "$n.ACCEPTED.sha256"
sha256sum *.ACCEPTED.sha256 > QR-NATIVE-ARITHMETIC-ACCEPTED.sha256
