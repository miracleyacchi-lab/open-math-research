#!/bin/bash
# No execution without parent approval and explicit current lock handoff.
set -euo pipefail
S="$(cd "$(dirname "$0")" && pwd)"; R="$(dirname "$S")"
V="$R/h3-dot-base-recovery/base/v"; C="$R/h3-dot-integration-candidates"; FB="$R/h3-dot-fb-lead"
W="$S/qr-group-generic-2039-v7"
[[ ! -e "$W" ]] || { echo 'fresh workdir required, no repeat';exit 5; }
(cd "$FB"; sha256sum -c <<'SUM'
7f3f2dd48fefd2538aa850a5e843e6c110a1fbde7a12474f4c54e72b6faf5963  FBCommonPolynomialSurjV3.olean
d3f4f054a207d95803159f4a544f89045d3ecf0bc45faf3e68930db9f3d2d65e  FBBlockSupportedCommonAmbientV3.olean
6f4cd880381fed0d240a2f237e583e41aba7a953a876598edab6fb71859a92fb  FBAugmentMatrix.olean
SUM
)
exec 9>"$R/h3-dot-lean.lock";flock -w 90 9 || exit 88
mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo); free=$(df -Pk "$S"|awk 'NR==2{print $4}')
echo "group generics mem=$mem disk=$free"; [[ "$mem" -ge 6000000 && "$free" -ge 1677722 ]] || exit 89
mkdir "$W"; modules=(QRGroupedTargetSampleV4_2039 QRGroupedTargetCommonV4_2039)
for M in "${modules[@]}";do cp "$S/$M.lean" "$S/${M}Type.lean" "$W/";done
printf 'mem_available_kib=%s\nfree_kib=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
cd "$V";source env65.sh
export LEAN_PATH="$W:$FB:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for M in "${modules[@]}";do
 case "$M" in QRCommon*)n=1;; QRGroupedRow*)n=2;;QRGroupedTargetSample*)n=2;;QRGroupedTargetCommon*)n=1;; esac
 for A in "$M" "${M}Type";do
   mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo);free=$(df -Pk "$S"|awk 'NR==2{print $4}')
   [[ "$mem" -ge 6000000 && "$free" -ge 1677722 ]] || exit 89
   set +e
   python3 "$C/run_monitored.py" 40 lean "${opts[@]}" -o "$A.olean" "$A.lean" > "$A.strict.log" 2>&1;a=$?;printf 'exit=%d\n' "$a" > "$A.strict.exit";tail -30 "$A.strict.log"
   if [[ "$a" != 0 ]];then echo "strict failed $A";exit "$a";fi
   python3 "$C/run_monitored.py" 40 leanchecker -v "$A" > "$A.kernel.log" 2>&1;b=$?;printf 'exit=%d\n' "$b" > "$A.kernel.exit";cat "$A.kernel.log"
   if [[ "$b" != 0 ]];then echo "K failed $A";exit "$b";fi
   set -e;grep -Fx "replaying $A" "$A.kernel.log"
   python3 - "$A.strict.log" "$n" <<'PY'
import re,sys
s=open(sys.argv[1]).read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');n=int(sys.argv[2])
assert len(rows)+none==n,(len(rows),none,n)
for row in rows: assert not {re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
PY
   sha256sum "$A.lean" "$A.olean" "$A.strict.log" "$A.strict.exit" "$A.kernel.log" "$A.kernel.exit" > "$A.checksums"
 done
 sha256sum "$M.checksums" "${M}Type.checksums" resource-gate.txt > "$M.ACCEPTED.sha256"
done
