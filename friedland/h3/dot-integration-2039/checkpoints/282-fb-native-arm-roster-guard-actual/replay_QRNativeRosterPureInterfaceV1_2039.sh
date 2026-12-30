#!/bin/bash
# Pure generic source interface only. Never import the literal 596 data or any shard.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
I=$R/h3-dot-integration-verified
C=$R/h3-dot-fa-window
D=$R/h3-dot-parent-restores/H3_V24_Direct1146
AR=$I/qr-native-arithmetic-2039-v1
S=$P/qr-native-roster596-source2039
T=$P/qr-native-roster596-type-audit-source2039
[[ $# -eq 1 && ! -e "$1" && ${H3_QR_ROSTER_PURE_PARENT_APPROVAL:-} == yes ]] || exit 5
W=$1
(cd "$S";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$S/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 986442f49d4d4910e360c3d0e092df3051774a9674e862f82f4a02ec1c7486b0
(cd "$AR";sha256sum -c QRNativeCycleSummedArithmeticV3_2039.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" QRNativeCycleSummedArithmeticV3_2039.status.txt;done)
(cd "$C";for n in QRVertexCheck2039 QExactReject2039;do sha256sum -c "$n.checksums" >/dev/null;grep -Fx 'exit=0' "$n.kernel-v.exit";done)
(cd "$D";for n in V24Exclusion1134 V24Reject1130 V24Convex1129 V24Bisect1128;do grep -E "  objects/$n.olean\$" SHA256SUMS | sha256sum -c -;done)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);avail=$(df --output=avail -B1 "$R" | tail -1|tr -d ' ')
[[ $mem -ge 5767168 && $avail -ge 1717986919 ]] || { echo "Resource gate: mem=$mem disk=$avail";exit 5; }
cap=3350
mkdir "$W";W=$(cd "$W" && pwd)
n=QRNativeRosterArithmetic2039
cp "$S/$n.lean" "$T/${n}Type.lean" "$W/"
printf 'mem_available_kib=%s\nlean_cap_mib=%s\ndisk_available_bytes=%s\n' "$mem" "$cap" "$avail" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$AR:$C:$D/objects:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python3 "$P/run_monitored.py" 40 lean "${opts[@]}" -o "$n.olean" "$n.lean" > "$n.strict.log" 2>&1
strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
if [[ $strict == 0 ]];then python3 "$P/run_monitored.py" 40 leanchecker -v "$n" > "$n.kernel.log" 2>&1;kernel=$?;fi
if [[ $kernel == 0 ]];then python3 "$P/run_monitored.py" 40 lean "${opts[@]}" -o "${n}Type.olean" "${n}Type.lean" > "$n.type.log" 2>&1;audit=$?;fi
if [[ $audit == 0 ]];then python3 "$P/run_monitored.py" 40 leanchecker -v "${n}Type" > "$n.type.kernel.log" 2>&1;kaudit=$?;fi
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
for suf in ['strict.log','type.log']:
 s=open(os.environ['N']+'.'+suf).read()
 rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 assert len(rows)+none==3
 for row in rows:assert not {x.strip() for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
 print(os.environ['N'],suf,'AXIOMS PASS',len(rows)+none)
PY
sha256sum "$n".* "${n}Type".* resource-gate.txt > QR-NATIVE-ROSTER-PURE-ACCEPTED.sha256
