#!/bin/bash
# Actual reviewed V3 pure scalar soundness + only the two existing exceptional pilot rows.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
C=$R/h3-dot-fa-window
D=$R/h3-dot-parent-restores/H3_V24_Direct1146
[[ $# -eq 1 && ! -e "$1" && ${H3_QR_NATIVE_ARITH_PARENT_APPROVAL:-} == yes ]] || exit 5
W=$1
(cd "$C"
 for n in QRVertexCheck2039 QRVertexFirst2039 QExactReject2039;do
  sha256sum -c "$n.checksums" >/dev/null;grep -Fx 'exit=0' "$n.kernel-v.exit"
 done
 for n in QRVertexFirst2039 QExactReject2039;do grep -Fx 'exit=0' "$n.types.exit";done
)
(cd "$D"; for n in V24Exclusion1134 V24Reject1130 V24Convex1129 V24Bisect1128;do grep -E "  objects/$n.olean\$" SHA256SUMS | sha256sum -c -;done)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
avail=$(df --output=avail -B1 "$R" | tail -1|tr -d ' ')
[[ $mem -ge 5767168 && $avail -ge 1717986919 ]] || { echo "Resource gate: mem=$mem disk=$avail";exit 5; }
cap=3350
mkdir "$W";W=$(cd "$W" && pwd)
modules=(QRNativeCycleSummedArithmeticV3_2039 QRNativeSummedArithmeticPilotV2_2039)
counts=(6 2)
for n in "${modules[@]}";do cp "$P"/"$n".lean "$P"/"${n}Type".lean "$W/";done
printf 'mem_available_kib=%s\nlean_cap_mib=%s\ndisk_available_bytes=%s\n' "$mem" "$cap" "$avail" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$C:$D/objects:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for j in "${!modules[@]}";do
 n=${modules[$j]};count=${counts[$j]}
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
 N="$n" COUNT="$count" python3 - <<'PY'
import re,os
for suf in ['strict.log','type.log']:
 s=open(os.environ['N']+'.'+suf).read()
 rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 assert len(rows)+none==int(os.environ['COUNT'])
 for row in rows:assert not {x.strip() for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
 print(os.environ['N'],suf,'AXIOMS PASS',len(rows)+none)
PY
 sha256sum "$n".* "${n}Type".* > "$n.ACCEPTED.sha256"
done
sha256sum *.ACCEPTED.sha256 resource-gate.txt > QR-NATIVE-ARITHMETIC-ACCEPTED.sha256
