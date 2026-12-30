#!/bin/bash
# Parent-approved exclusive lock slot only. No accepted proof replay.
set -euo pipefail
S="$(cd "$(dirname "$0")" && pwd)";R="$(dirname "$S")"
V="$R/h3-dot-base-recovery/base/v"; C="$R/h3-dot-integration-candidates"; FB="$R/h3-dot-fb-lead"
GR="$S/qr-group-generic-2039-v5"; TG="$S/qr-group-generic-2039-v7"
LT="$S/qr-local-template-2039-v2"
(cd "$LT";sha256sum -c QRLocalOriginalTemplate2039.ACCEPTED.sha256 >/dev/null;sha256sum -c QRLocalOriginalTemplate2039.checksums >/dev/null)
LR="$S/qr-local-template-2039-v3"
(cd "$LR";sha256sum -c QRLocalPairBasicReadsV3_2039.ACCEPTED.sha256 >/dev/null;sha256sum -c QRLocalPairBasicReadsV3_2039.checksums >/dev/null)
W="$S/qr-local-widthone-2039-v4"
[[ ! -e "$W" ]] || { echo 'fresh workdir required';exit 5; }
(cd "$FB";sha256sum -c <<'SUM'
af9d83c7d63248c12908fd8b3eec52b169313c1f661f529a5a2cc0a9837f76c7  FBLocalAmbientEmbeddingV3.olean
87dc623ce08227b4b7b6098c8e4e3d085c6a088889cb86e69ce8288af72f66de  FBV4SubfamilyIntoFullLocal.lean
bcbe6bd4b5c278eb5c42f5bfd634088f2ceb4fcf4b31c4891310cbb32623aac9  FBV4SubfamilyIntoFullLocalType.lean
6f4cd880381fed0d240a2f237e583e41aba7a953a876598edab6fb71859a92fb  FBAugmentMatrix.olean
SUM
)
(cd "$GR";sha256sum -c QRGroupedRowEliminationV3_2039.ACCEPTED.sha256 >/dev/null;sha256sum -c QRGroupedRowEliminationV3_2039.checksums >/dev/null)
(cd "$TG";for m in QRGroupedTargetSampleV4_2039 QRGroupedTargetCommonV4_2039;do sha256sum -c "$m.ACCEPTED.sha256" >/dev/null;sha256sum -c "$m.checksums" >/dev/null;done)
exec 9>"$R/h3-dot-lean.lock";flock -w90 9 || exit 88
mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo);free=$(df -Pk "$S"|awk 'NR==2{print $4}')
echo "shared reindex mem=$mem disk=$free";[[ "$mem" -ge 6000000 && "$free" -ge 1677722 ]] || exit 89
mkdir "$W";modules=(QRSameWidthOneLocalV4_2039)
for M in "${modules[@]}";do
 case "$M" in FBV4*)src="$FB";;*)src="$S";;esac
 cp "$src/$M.lean" "$src/${M}Type.lean" "$W/"
done
printf 'mem_available_kib=%s\nfree_kib=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
cd "$V"; source env65.sh
export LEAN_PATH="$W:$LR:$LT:$GR:$TG:$FB:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for M in "${modules[@]}";do
 case "$M" in FBV4*|QROne*)n=1;;QRLocalOriginal*)n=3;;QRLocalPairBasic*)n=5;;QRSameWidthOne*)n=1;;esac
 for A in "$M" "${M}Type";do
  mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo);free=$(df -Pk "$S"|awk 'NR==2{print $4}')
  [[ "$mem" -ge 6000000 && "$free" -ge 1677722 ]] || exit 89
  set +e
  python3 "$C/run_monitored.py" 40 lean "${opts[@]}" -o "$A.olean" "$A.lean" > "$A.strict.log" 2>&1;a=$?;printf 'exit=%d\n' "$a" > "$A.strict.exit";tail -35 "$A.strict.log"
  if [[ "$a" != 0 ]];then echo "strict failed $A";exit "$a";fi
  python3 "$C/run_monitored.py" 40 leanchecker -v "$A" > "$A.kernel.log" 2>&1;b=$?;printf 'exit=%d\n' "$b" > "$A.kernel.exit";cat "$A.kernel.log"
  if [[ "$b" != 0 ]];then echo "K failed $A";exit "$b";fi
  set -e;grep -Fx "replaying $A" "$A.kernel.log"
  python3 - "$A.strict.log" "$n" <<'PY'
import re,sys
s=open(sys.argv[1]).read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');n=int(sys.argv[2]);assert len(rows)+none==n
for row in rows: assert not {re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
PY
  sha256sum "$A.lean" "$A.olean" "$A.strict.log" "$A.strict.exit" "$A.kernel.log" "$A.kernel.exit" > "$A.checksums"
 done
 sha256sum "$M.checksums" "${M}Type.checksums" resource-gate.txt > "$M.ACCEPTED.sha256"
done
