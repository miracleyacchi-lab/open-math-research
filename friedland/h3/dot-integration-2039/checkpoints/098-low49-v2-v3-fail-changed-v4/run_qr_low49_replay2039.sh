#!/bin/bash
# Approved only after root's exact geometry/FA/literature lock order.
set -euo pipefail
S="$(cd "$(dirname "$0")" && pwd)"; R="$(dirname "$S")"
V="$R/h3-dot-base-recovery/base/v"
C="$R/h3-dot-integration-candidates"
F="$R/h3-dot-integration-verified/selected-finite-core-2039-v1"
A="$R/h3-dot-integration-verified/selected-DP29-stage-A2039-v1"
B="$R/h3-dot-integration-verified/selected-DP29-stage-B2039-v1"
D="$R/h3-dot-integration-verified/selected-DP29-stage-C2039-v1"
H="$R/h3-dot-integration-verified/strong49-selected-2039-v1"
W="$S/qr-low49-selected-2039-v2"; [[ ! -e "$W" ]] || { echo 'fresh workdir required, no repeat';exit 5; }
(cd "$H";sha256sum -c STRONG49-SELECTED-ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected.status.txt;grep -Fx 'K_exit=0' selected.status.txt)
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null)
for n in A B C;do
 dir="$R/h3-dot-integration-verified/selected-DP29-stage-${n}2039-v1"
 (cd "$dir";sha256sum -c "DP-STAGE-$n-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt)
done
exec 9>"$R/h3-dot-lean.lock"
flock -w 90 9 || exit 88
mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo);free=$(df -Pk "$S"|awk 'NR==2{print $4}')
echo "low49 mem=$mem disk=$free";[[ "$mem" -ge 6000000 && "$free" -ge 1048576 ]] || exit 89
mkdir "$W"
cp "$S"/{QRLiveLoss49AtActualPeakV2_2039,QRLoss49FromOriginalMxV2_2039}.lean "$W/"
printf 'mem_available_kib=%s\nfree_kib=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
cd "$V";source env65.sh
export LEAN_PATH="$W:$H:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for M in QRLiveLoss49AtActualPeakV2_2039 QRLoss49FromOriginalMxV2_2039;do
 set +e
 python3 "$C/run_monitored.py" 90 lean "${opts[@]}" -o "$M.olean" "$M.lean" > "$M.strict.log" 2>&1;a=$?;printf 'exit=%d\n' "$a" > "$M.strict.exit";tail -20 "$M.strict.log"
 if [[ "$a" != 0 ]];then echo "strict failed $M";exit "$a";fi
 python3 "$C/run_monitored.py" 90 leanchecker -v "$M" > "$M.kernel.log" 2>&1;b=$?;printf 'exit=%d\n' "$b" > "$M.kernel.exit";cat "$M.kernel.log"
 if [[ "$b" != 0 ]];then echo "K failed $M";exit "$b";fi
 set -e
 grep -Fx "replaying $M" "$M.kernel.log"
 sha256sum "$M.lean" "$M.olean" "$M.strict.log" "$M.strict.exit" "$M.kernel.log" "$M.kernel.exit" > "$M.checksums"
done
cat > QRLow49Types2039.lean <<'T'
import QRLoss49FromOriginalMxV2_2039
#check RectangularH3.PaperPencil.qrLiveLoss49AtActualPeak2039
#check RectangularH3.PaperPencil.qrLoss49FromOriginalMx2039
#print axioms RectangularH3.PaperPencil.qrLiveLoss49AtActualPeak2039
#print axioms RectangularH3.PaperPencil.qrLoss49FromOriginalMx2039
T
set +e
python3 "$C/run_monitored.py" 90 lean "${opts[@]}" -o QRLow49Types2039.olean QRLow49Types2039.lean > type.log 2>&1;s=$?;printf 'exit=%d\n' "$s" > type.exit;cat type.log;[[ "$s" = 0 ]] || exit "$s"
python3 "$C/run_monitored.py" 90 leanchecker -v QRLow49Types2039 > type.kernel.log 2>&1;b=$?;printf 'exit=%d\n' "$b" > type.kernel.exit;cat type.kernel.log;[[ "$b" = 0 ]] || exit "$b"
set -e
grep -Fx 'replaying QRLow49Types2039' type.kernel.log
python3 - <<'PY'
import re
s=open('type.log').read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
assert len(rows)+none==2
for row in rows:assert not {x.strip() for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
PY
sha256sum QRLow49Types2039.{lean,olean} type.* > QRLow49Types2039.checksums
sha256sum *.checksums resource-gate.txt > QRLow49-V2-ACCEPTED.sha256
