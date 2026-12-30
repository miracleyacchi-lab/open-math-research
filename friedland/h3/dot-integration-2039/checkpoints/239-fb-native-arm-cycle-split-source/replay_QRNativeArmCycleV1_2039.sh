#!/bin/bash
# Exact one native arm/cycle decomposition, after explicit parent slot.
# No pending arithmetic or B2 chart import, no accepted proof replay.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
I=$R/h3-dot-integration-verified
C=$R/h3-dot-fa-window
FB=$R/h3-dot-fb-lead
F=$I/selected-finite-core-2039-v1
A=$I/selected-DP29-stage-A2039-v1
B=$I/selected-DP29-stage-B2039-v1
D=$I/selected-DP29-stage-C2039-v1
S=$I/strong49-selected-2039-v1
X=$I/selected-flexible-v4-2039-v2
Q=$C/qr-low49-selected-2039-v4
OC=$C/qr-flexible-rows-selected2039-v5
PV=$C/qr-native-lambda-fibre2039-v4
L=$C/qr-native-lambda-fibre2039-v5
N=$C/qr-native-joint-supply2039-v8
J=$C/qr-native-joint-supply2039-v10
G=$I/qr-actual-variable-overlap-2039-v1
H=$I/qr-actual-highoff-arm-2039-v1
[[ $# -eq 1 && ! -e "$1" ]] || { echo 'need fresh workdir';exit 5; }
[[ ${H3_QR_NATIVE_ARM_CYCLE_PARENT_APPROVAL:-} == yes ]] || { echo 'need explicit parent slot approval';exit 5; }
W=$1
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected-core.accepted-status.txt;grep -Fx 'K_exit=0' selected-core.accepted-status.txt)
for n in A B C;do dir=$I/selected-DP29-stage-${n}2039-v1
 (cd "$dir";sha256sum -c "DP-STAGE-$n-ACCEPTED.sha256" >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" stage.status.txt;done)
done
for spec in "$S:STRONG49-SELECTED-ACCEPTED.sha256" "$X:FLEXIBLE-V4-SELECTED-ACCEPTED.sha256";do
 IFS=: read -r dir manifest <<< "$spec"
 (cd "$dir";sha256sum -c "$manifest" >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" selected.status.txt;done)
done
(cd "$Q";sha256sum -c QRLow49-V4-ACCEPTED.sha256 >/dev/null
 for checksum in QRLiveLoss49AtActualPeakV4_2039.checksums QRLoss49FromOriginalMxV4_2039.checksums QRLow49Types2039.checksums;do sha256sum -c "$checksum" >/dev/null;done
 for e in *.strict.exit *.kernel.exit type.exit type.kernel.exit;do grep -Fx 'exit=0' "$e";done)
for spec in "$OC:QROriginalOwnedCoreV5_2039:QR-OWNED-CORE-V5-ACCEPTED.sha256" "$PV:QRActualFramePivotInjectiveV4_2039:QR-ACTUAL-FRAME-PIVOT-V4-ACCEPTED.sha256" "$L:QRActualNativeLambdaFixedFibreV5_2039:QR-NATIVE-LAMBDA-FIBRE-V5-ACCEPTED.sha256" "$N:QRActualRowRangeAnn2039:QR-ROW-RANGE-ANN-ACCEPTED.sha256" "$J:QRActualNativeJointRowSupplyV10_2039:QR-ACTUAL-JOINT-SUPPLY-V10-ACCEPTED.sha256";do
 IFS=: read -r dir mod manifest <<< "$spec"
 (cd "$dir";sha256sum -c "$manifest" >/dev/null;sha256sum -c "$mod.checksums" >/dev/null;sha256sum -c "${mod}Type.checksums" >/dev/null
  for f in "$mod.strict.exit" "$mod.kernel.exit" "${mod}Type.strict.exit" "${mod}Type.kernel.exit";do grep -Fx 'exit=0' "$f";done)
done
test "$(sha256sum "$J/QRActualNativeJointRowSupplyV10_2039.olean"|cut -d' ' -f1)" = e555a2937ba3f2190e2e66e9ebc143cbac337f110e6592ae4bf3e26ad6ff6864
(cd "$G";sha256sum -c QRActualTerminalOverlapSumV5_2039.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" QRActualTerminalOverlapSumV5_2039.status.txt;done)
(cd "$H";sha256sum -c QR-HIGHOFF-ARM-ACCEPTED.sha256 >/dev/null;sha256sum -c QRActualTerminalArmBound2039.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" QRActualTerminalArmBound2039.status.txt;done)
(cd "$FB";for mod in FBActualFlexibleRowsSelectedV5_2039 FBFlexibleJointSelectedV6_2039 FBFlexibleStrong50SelectedV6_2039 FBStrong50FullRosterSelectedV7_2039;do
 sha256sum -c "$mod.checksums" >/dev/null;sha256sum -c "${mod}Type.checksums" >/dev/null
 for f in "$mod.strict.exit" "$mod.kernel.exit" "${mod}Type.strict.exit" "${mod}Type.kernel.exit";do grep -Fx 'exit=0' "$f";done
done
python3 - <<'PY'
import json,hashlib
from pathlib import Path
rows=json.loads(Path("FB-Owner-Joint-Verified-SHA256.json").read_text())
seen=set()
for name,size,sha,*_ in rows:
 if name.startswith(("FBOwnerRowsInImagesV3.","FBOwnerRowsInImagesV3Type.","FBOwnerPolynomialRowsV3.","FBOwnerPolynomialRowsV3Type.")):
  p=Path(name)
  assert p.stat().st_size==size and hashlib.sha256(p.read_bytes()).hexdigest()==sha,name
  seen.add(name)
assert {'FBOwnerRowsInImagesV3.olean','FBOwnerPolynomialRowsV3.olean'}<=seen
print("Exact accepted generic owner dependencies SHA PASS")
PY
)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable: no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 5767168 ]] || { echo "Insufficient RAM $mem";exit 5; }
cap=4000; [[ $mem -lt 6710887 ]] || cap=4500; [[ $mem -lt 6815744 ]] || cap=4800
avail=$(df --output=avail -B1 "$R" | tail -1|tr -d ' ')
[[ $avail -ge 1717986919 ]] || { echo "Disk below 1.6GiB pre-start $avail";exit 5; }
mkdir "$W";W=$(cd "$W" && pwd)
mod=QRActualNativeArmCycleOfOfferV3_2039
cp "$P"/"$mod".lean "$P"/"${mod}Type".lean "$W/"
printf 'mem_available_kib=%s\nlean_cap_mib=%s\ndisk_available_bytes=%s\n' "$mem" "$cap" "$avail" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$J:$N:$L:$PV:$H:$G:$FB:$OC:$X:$Q:$S:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "$mod.olean" "$mod.lean" > "$mod.strict.log" 2>&1
strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
if [[ $strict == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "$mod" > "$mod.kernel.log" 2>&1;kernel=$?;fi
if [[ $kernel == 0 ]];then python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "${mod}Type.olean" "${mod}Type.lean" > "$mod.type.log" 2>&1;audit=$?;fi
if [[ $audit == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "${mod}Type" > "$mod.type.kernel.log" 2>&1;kaudit=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$kaudit" > "$mod.status.txt"
cat "$mod.status.txt";tail -10 "$mod.strict.log"
if [[ $strict != 0 || $kernel != 0 || $audit != 0 || $kaudit != 0 ]];then
 sha256sum "$mod".* "${mod}Type".* > "$mod.FAILED.sha256";exit 6
fi
grep -Fx "replaying $mod" "$mod.kernel.log"
grep -Fx "replaying ${mod}Type" "$mod.type.kernel.log"
MOD="$mod" python3 - <<'PY'
import os,re
for suf in ['strict.log','type.log']:
 s=open(os.environ['MOD']+'.'+suf).read()
 rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 assert len(rows)+none==1
 for row in rows:assert not {x.strip() for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
 print(suf,'AXIOMS PASS',len(rows)+none)
PY
sha256sum "$mod".* "${mod}Type".* resource-gate.txt > QR-ACTUAL-NATIVE-ARM-CYCLE-ACCEPTED.sha256
