#!/bin/bash
# Single independently authorized original V4LocalWitness 10 bridge only, no accepted/generic replay.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
S=$P/row154-pairs10-11-structural-v4-source2039
FB=$R/h3-dot-fb-lead
QRG=$R/h3-dot-fa-window/qr-group-generic-2039-v5
[[ $# -eq 1 && ! -e "$1" && ${H3_ROW154_PAIR10_V4_PARENT_APPROVAL:-} == yes ]] || exit 5
W=$1
test "$(sha256sum "$S/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = dec97a487ce2525b9b74e77fbacf49bf4e9bec046272394636cd3670a0510fbf
(cd "$S";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
(cd "$R";sha256sum -c "$S/PHYSICAL-PROVIDER-MANIFEST.sha256" >/dev/null)
(cd "$FB";sha256sum -c FBSameMarkedGroupAlgebraV3_2039.checksums FBSameMarkedGroupAlgebraV3_2039Type.checksums >/dev/null)
(cd "$QRG";sha256sum -c QRGroupedRowEliminationV3_2039.ACCEPTED.sha256 QRGroupedRowEliminationV3_2039.checksums QRGroupedRowEliminationV3_2039Type.checksums >/dev/null)
grep -Fx "replaying FBCoordinateReceiverQuotientV3" "$FB/FBCoordinateReceiverQuotientV3.kernel.log"
PREV=$R/h3-dot-integration-verified/row154-coordinate-target-2039-v1
test "$(sha256sum "$PREV/ROW154-COORDTARGET-ACCEPTED.sha256"|cut -d' ' -f1)" = 09d49f320a6a208f0f70948c3cd9471e4308bbbac8c4efb026fefb9ba003da33
test "$(sha256sum "$PREV/FBSMGroupedCoordinateTarget2039.olean"|cut -d' ' -f1)" = 90fef52faa8d912e923e69fa8fc9d80ff5ec300548022726d07be9936156b98e
(cd "$PREV";sha256sum -c ROW154-COORDTARGET-ACCEPTED.sha256 FBSMGroupedCoordinateTarget2039.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBSMGroupedCoordinateTarget2039.status.txt;done)
(cd "$FB";for mod in FBSameMarked27LayoutV2_2039 FBSameMarkedActualMatrixV3_2039 FBSameMarkedPolynomialsV2_2039 FBSameMarkedRowEquivV2_2039 FBSameMarkedLayout2039 FBV4SameMarkedStructural8V3_2039;do sha256sum -c "$mod.checksums" "${mod}Type.checksums" >/dev/null;done)
FAIL=$R/h3-dot-integration-verified/row154-sm27source-2039-v1
test "$(sha256sum "$FAIL/FBSM27MarkedSingletonSource2039.FAILED.sha256"|cut -d' ' -f1)" = 725bd2c93a300b3845d74721be4435ea2f2882975d43fbd12db31f786d5b2001
(cd "$FAIL";sha256sum -c FBSM27MarkedSingletonSource2039.FAILED.sha256 >/dev/null;grep -Fx strict_exit=1 FBSM27MarkedSingletonSource2039.status.txt)
SM=$R/h3-dot-integration-verified/row154-sm27source-v2-2039-v1
QRS=$R/h3-dot-fa-window/qr-shared-reindex-2039-v1
test "$(sha256sum "$SM/ROW154-SM27SOURCE-V2-ACCEPTED.sha256"|cut -d' ' -f1)" = 0a13f8b041c1a7745d11d0f1eff85cbc2e327528e46682a638dfdc60cfba63c5
test "$(sha256sum "$SM/FBSM27MarkedSingletonSourceV2_2039.olean"|cut -d' ' -f1)" = a334bc4cb83b47cd1b9c3a64307c8553525bd700f8a13e3eabef6bead8f0b2c7
(cd "$SM";sha256sum -c ROW154-SM27SOURCE-V2-ACCEPTED.sha256 FBSM27MarkedSingletonSourceV2_2039.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBSM27MarkedSingletonSourceV2_2039.status.txt;done)
(cd "$QRS";sha256sum -c FBV4SubfamilyIntoFullLocal.ACCEPTED.sha256 FBV4SubfamilyIntoFullLocal.checksums FBV4SubfamilyIntoFullLocalType.checksums >/dev/null)
(cd "$FB";sha256sum -c FBSameMarkedFlattenV2_2039.checksums FBSameMarkedFlattenV2_2039Type.checksums >/dev/null;grep -Fx "replaying FBV4LocalOriginalTemplateV5_2039" FBV4LocalOriginalTemplateV5_2039.kernel.log;grep -Fx "replaying FBLocalAmbientEmbeddingV3" FBLocalAmbientEmbeddingV3.kernel.log)
FAIL10=$R/h3-dot-integration-verified/row154-pair10-structural-v2-2039-v1
test "$(sha256sum "$FAIL10/FBV4Pair10SM27StructuralV2_2039.FAILED.sha256"|cut -d' ' -f1)" = 7b640229e86910fd7b3fe37f0bbded7efb4ce78a5988107b101e25e785dc2a9f
(cd "$FAIL10";sha256sum -c FBV4Pair10SM27StructuralV2_2039.FAILED.sha256 >/dev/null;grep -Fx strict_exit=1 FBV4Pair10SM27StructuralV2_2039.status.txt)
FAIL10V3=$R/h3-dot-integration-verified/row154-pair10-structural-v3-2039-v1
test "$(sha256sum "$FAIL10V3/FBV4Pair10SM27StructuralV3_2039.FAILED.sha256"|cut -d' ' -f1)" = d9f056310b0893a4545e89292a0a4da8135607af7b02536145d8ac1167a4e720
(cd "$FAIL10V3";sha256sum -c FBV4Pair10SM27StructuralV3_2039.FAILED.sha256 >/dev/null;grep -Fx strict_exit=1 FBV4Pair10SM27StructuralV3_2039.status.txt)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
avail=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 5767168 && $avail -ge 1717986919 ]] || { echo "Resource gate mem=$mem disk=$avail";exit 5; }
cap=3350
limit=1
mkdir "$W";W=$(cd "$W" && pwd)
mods=(FBV4Pair10SM27StructuralV4_2039)
counts=(1)
for n in "${mods[@]}";do cp "$S/$n.lean" "$S/${n}Type.lean" "$W/";done
cp "$S/SOURCE-MANIFEST.sha256" "$W/"
printf 'mem_available_kib=%s
lean_cap_mib=%s
disk_available_bytes=%s
max_modules=%s
prior_modules_replayed=0
physical_rank_test=none
' "$mem" "$cap" "$avail" "$limit" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$SM:$PREV:$QRS:$QRG:$FB:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for ((j=0;j<limit;j++));do
 n=${mods[$j]};cnt=${counts[$j]}
 set +e
 python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "$n.olean" "$n.lean" > "$n.strict.log" 2>&1
 strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
 if [[ $strict == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "$n" > "$n.kernel.log" 2>&1;kernel=$?;fi
 if [[ $kernel == 0 ]];then python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "${n}Type.olean" "${n}Type.lean" > "$n.type.log" 2>&1;audit=$?;fi
 if [[ $audit == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "${n}Type" > "$n.type.kernel.log" 2>&1;kaudit=$?;fi
 set -e
 printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$kaudit" > "$n.status.txt"
 cat "$n.status.txt";tail -15 "$n.strict.log"
 if [[ $strict != 0 || $kernel != 0 || $audit != 0 || $kaudit != 0 ]];then
    sha256sum "$n".* "${n}Type".* > "$n.FAILED.sha256";exit 6
 fi
 grep -Fx "replaying $n" "$n.kernel.log"
 grep -Fx "replaying ${n}Type" "$n.type.kernel.log"
 N="$n" CNT="$cnt" python3 - <<'PY'
import re,os
for suf in ('strict.log','type.log'):
 s=open(os.environ['N']+'.'+suf).read()
 rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 assert len(rows)+none==int(os.environ['CNT']),(suf,len(rows)+none)
 for row in rows:
  names={re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in row.split(',') if x.strip()}
  assert not names-{'propext','Classical.choice','Quot.sound'},names
 print(os.environ['N'],suf,'AXIOMS PASS',len(rows)+none)
PY
 sha256sum "$n".* "${n}Type".* > "$n.ACCEPTED.sha256"
done
sha256sum *.ACCEPTED.sha256 resource-gate.txt SOURCE-MANIFEST.sha256 > ROW154-PAIR10-V4-ACCEPTED.sha256
