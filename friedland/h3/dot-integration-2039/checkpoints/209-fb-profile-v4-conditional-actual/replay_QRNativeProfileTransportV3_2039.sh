#!/bin/bash
# SOURCE-ONLY runner until parent slot explicitly opens after FA/floor.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
F=$R/h3-dot-integration-verified/selected-finite-core-2039-v1
A=$R/h3-dot-integration-verified/selected-DP29-stage-A2039-v1
B=$R/h3-dot-integration-verified/selected-DP29-stage-B2039-v1
D=$R/h3-dot-integration-verified/selected-DP29-stage-C2039-v1
S=$R/h3-dot-integration-verified/strong49-selected-2039-v1
Q=$R/h3-dot-fa-window/qr-low49-selected-2039-v4
X=$R/h3-dot-integration-verified/selected-flexible-v4-2039-v2
C8=$R/h3-dot-fa-window/qr-flexible-weak2039-v8
C10=$R/h3-dot-fa-window/qr-flexible-weak2039-v10
OC=$R/h3-dot-fa-window/qr-flexible-rows-selected2039-v5
[[ $# -eq 1 && ! -e "$1" ]] || { echo 'need fresh workdir';exit 5; }
[[ ${H3_QR_NATIVE_PROFILE_PARENT_APPROVAL:-} == yes ]] || { echo 'need explicit parent slot approval';exit 5; }
W=$1
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected-core.accepted-status.txt;grep -Fx 'K_exit=0' selected-core.accepted-status.txt)
for n in A B C;do
 dir=$R/h3-dot-integration-verified/selected-DP29-stage-${n}2039-v1
 (cd "$dir";sha256sum -c "DP-STAGE-$n-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt)
done
(cd "$S";sha256sum -c STRONG49-SELECTED-ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected.status.txt;grep -Fx 'K_exit=0' selected.status.txt;grep -Fx 'import_audit_exit=0' selected.status.txt;grep -Fx 'import_audit_K_exit=0' selected.status.txt)
(cd "$Q";sha256sum -c QRLow49-V4-ACCEPTED.sha256 >/dev/null
 for checksum in QRLiveLoss49AtActualPeakV4_2039.checksums QRLoss49FromOriginalMxV4_2039.checksums QRLow49Types2039.checksums;do
    sha256sum -c "$checksum" >/dev/null
 done
 for e in *.strict.exit *.kernel.exit type.exit type.kernel.exit;do grep -Fx 'exit=0' "$e";done)
(cd "$X";sha256sum -c FLEXIBLE-V4-SELECTED-ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected.status.txt;grep -Fx 'K_exit=0' selected.status.txt;grep -Fx 'import_audit_exit=0' selected.status.txt;grep -Fx 'import_audit_K_exit=0' selected.status.txt)
for pair in "$C8:QROriginalWeakSeedCoreV8_2039:QR-Weak-SeedCore-V8-ACCEPTED.sha256" "$C10:QROriginalWeakProfileV10_2039:QR-Weak-Profile-V10-ACCEPTED.sha256";do
 IFS=: read -r dir mod manifest <<< "$pair"
 (cd "$dir";sha256sum -c "$manifest" >/dev/null;sha256sum -c "$mod.checksums" >/dev/null;sha256sum -c "${mod}Type.checksums" >/dev/null
  for f in "$mod.strict.exit" "$mod.kernel.exit" "${mod}Type.strict.exit" "${mod}Type.kernel.exit";do grep -Fx 'exit=0' "$f";done)
done
test "$(sha256sum "$C8/QROriginalWeakSeedCoreV8_2039.olean"|cut -d' ' -f1)" = 3fc9fd776bf0948d16394e21207627d4eab852b721c20a291be8c17b4dc282bf
test "$(sha256sum "$C10/QROriginalWeakProfileV10_2039.olean"|cut -d' ' -f1)" = 4cc40da26a84cfc73e455c4155a51a732fb51b6b53326e4c2329ee9d4e5bfb8b
(cd "$OC";sha256sum -c QR-OWNED-CORE-V5-ACCEPTED.sha256 >/dev/null;sha256sum -c QROriginalOwnedCoreV5_2039.checksums >/dev/null;sha256sum -c QROriginalOwnedCoreV5_2039Type.checksums >/dev/null
 for f in QROriginalOwnedCoreV5_2039.strict.exit QROriginalOwnedCoreV5_2039.kernel.exit QROriginalOwnedCoreV5_2039Type.strict.exit QROriginalOwnedCoreV5_2039Type.kernel.exit;do grep -Fx 'exit=0' "$f";done)
test "$(sha256sum "$OC/QROriginalOwnedCoreV5_2039.olean"|cut -d' ' -f1)" = 2a4f31b18f4d03658553dc598f7a31afc2249d52e9c7ff7e64be434f282cbeac
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable: no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 5767168 ]] || { echo "Insufficient RAM $mem";exit 5; }
cap=4000; [[ $mem -lt 6710887 ]] || cap=4500; [[ $mem -lt 6815744 ]] || cap=4800
avail=$(df --output=avail -B1 "$R" | tail -1|tr -d ' ')
[[ $avail -ge 1717986919 ]] || { echo "Disk below 1.6GiB pre-start $avail";exit 5; }
mkdir "$W";W=$(cd "$W" && pwd)
# Certificate now owns native ambient terminal construction; do not duplicate it.
# Only exact native profile field transport; no accepted module replay.
modules=(QRActualNativeProfileTransportV2_2039)
counts=(1)
for n in "${modules[@]}";do cp "$P"/"$n".lean "$P"/"${n}Type".lean "$W/";done
printf 'mem_available_kib=%s\nlean_cap_mib=%s\ndisk_available_bytes=%s\n' "$mem" "$cap" "$avail" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$C10:$C8:$OC:$X:$Q:$S:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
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
 cat "$n.status.txt";tail -5 "$n.strict.log"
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
sha256sum *.ACCEPTED.sha256 resource-gate.txt > QR-NATIVE-PROFILE-TRANSPORT-ACCEPTED.sha256

