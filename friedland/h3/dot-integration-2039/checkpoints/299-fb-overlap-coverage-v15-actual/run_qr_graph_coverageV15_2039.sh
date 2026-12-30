#!/bin/bash
# Run only after explicit parent-approved lock handoff from FA.
set -euo pipefail
S="$(cd "$(dirname "$0")" && pwd)"; R="$(dirname "$S")"
V="$R/h3-dot-base-recovery/base/v"; C="$R/h3-dot-integration-candidates"; I="$R/h3-dot-integration-verified"
F="$I/selected-finite-core-2039-v1"; A="$I/selected-DP29-stage-A2039-v1"; B="$I/selected-DP29-stage-B2039-v1"; D="$I/selected-DP29-stage-C2039-v1"
H="$I/strong49-selected-2039-v1"; J="$I/selected-flexible-v4-2039-v2"
O="$S/qr-flexible-rows-selected2039-v5"
ROW="$S/qr-chart-row-pivot2039-v2"
(cd "$ROW";sha256sum -c QR-ROW-PIVOT-CHART-ACCEPTED.sha256 >/dev/null;for f in QRPhysicalRowPivotChartV2_2039*.checksums;do sha256sum -c "$f" >/dev/null;done)
CORE="$S/qr-dependent-chart2039-v7"
(cd "$CORE";sha256sum -c QROverlapDepChartCoreV7_2039.ACCEPTED.sha256 >/dev/null;for f in QROverlapDepChartCoreV7_2039*.checksums;do sha256sum -c "$f" >/dev/null;done)
CNT="$S/qr-dependent-chart2039-v8"; DEP="$S/qr-dependent-chart2039-v9"
(cd "$CNT";sha256sum -c QROverlapDepChartCountV8_2039.ACCEPTED.sha256 >/dev/null;for f in QROverlapDepChartCountV8_2039*.checksums;do sha256sum -c "$f" >/dev/null;done)
(cd "$DEP";sha256sum -c QR-DEPENDENT-CHART-V9-ACCEPTED.sha256 >/dev/null;for f in *.ACCEPTED.sha256 *.checksums;do sha256sum -c "$f" >/dev/null;done)
GRAPH="$S/qr-graph-coverage2039-v12"
(cd "$GRAPH";sha256sum -c QRChartGraphPivotsV9_2039.ACCEPTED.sha256 >/dev/null;for f in QRChartGraphPivotsV9_2039*.checksums;do sha256sum -c "$f" >/dev/null;done)
SEL="$S/qr-graph-coverage2039-v14"
(cd "$SEL";sha256sum -c QRChartSelectedColumnFramesV11_2039.ACCEPTED.sha256 >/dev/null;for f in QRChartSelectedColumnFramesV11_2039*.checksums;do sha256sum -c "$f" >/dev/null;done)
W="$S/qr-graph-coverage2039-v15"; [[ ! -e "$W" ]] || { echo 'fresh workdir required, no repeat';exit 5; }
(cd "$O";sha256sum -c QR-OWNED-CORE-V5-ACCEPTED.sha256 >/dev/null; for f in QROriginalOwnedCoreV5_2039*.checksums;do sha256sum -c "$f" >/dev/null;done)
(cd "$J";sha256sum -c FLEXIBLE-V4-SELECTED-ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected.status.txt;grep -Fx 'K_exit=0' selected.status.txt;grep -Fx 'import_audit_exit=0' selected.status.txt;grep -Fx 'import_audit_K_exit=0' selected.status.txt)
(cd "$H";sha256sum -c STRONG49-SELECTED-ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected.status.txt;grep -Fx 'K_exit=0' selected.status.txt)
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null)
for n in A B C;do dir="$I/selected-DP29-stage-${n}2039-v1";(cd "$dir";sha256sum -c "DP-STAGE-$n-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt);done
exec 9>"$R/h3-dot-lean.lock";flock -w 90 9 || exit 88
mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo);free=$(df -Pk "$S"|awk 'NR==2{print $4}')
echo "flex rows mem=$mem disk=$free";[[ "$mem" -ge 6000000 && "$free" -ge 1677722 ]] || exit 89
mkdir "$W";cp "$S"/QRActualDependentOverlapCoverageV15_2039{,Type}.lean "$W/"
printf 'mem_available_kib=%s\nfree_kib=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
cd "$V";source env65.sh
export LEAN_PATH="$W:$SEL:$GRAPH:$DEP:$CNT:$CORE:$ROW:$S:$O:$J:$H:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
(cd "$S";sha256sum -c QRSharedAdjugateV3_2039.checksums >/dev/null)
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for M in QRActualDependentOverlapCoverageV15_2039 QRActualDependentOverlapCoverageV15_2039Type;do
 set +e
 python3 "$C/run_monitored.py" 45 lean "${opts[@]}" -o "$M.olean" "$M.lean" > "$M.strict.log" 2>&1;a=$?;printf 'exit=%d\n' "$a" > "$M.strict.exit";tail -30 "$M.strict.log"
 if [[ "$a" != 0 ]];then echo "strict failed $M";exit "$a";fi
 python3 "$C/run_monitored.py" 45 leanchecker -v "$M" > "$M.kernel.log" 2>&1;b=$?;printf 'exit=%d\n' "$b" > "$M.kernel.exit";cat "$M.kernel.log"
 if [[ "$b" != 0 ]];then echo "K failed $M";exit "$b";fi
 set -e;grep -Fx "replaying $M" "$M.kernel.log"
 case $M in *Type) python3 - "$M.strict.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');n=2 if 'Coverage' in sys.argv[1] else (5 if 'GraphPivots' in sys.argv[1] else 4)
assert len(rows)+none==n
for row in rows: assert not {x.strip() for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
PY
 ;;esac
 sha256sum "$M.lean" "$M.olean" "$M.strict.log" "$M.strict.exit" "$M.kernel.log" "$M.kernel.exit" > "$M.checksums"
 case "$M" in
  *Type)
   T="${M%Type}"
   sha256sum "$T".checksums "$M".checksums resource-gate.txt > "$T.ACCEPTED.sha256"
   echo "ACCEPTED $T";;
 esac
done
sha256sum *.ACCEPTED.sha256 > QR-GRAPH-COVERAGE-V15-ACCEPTED.sha256
