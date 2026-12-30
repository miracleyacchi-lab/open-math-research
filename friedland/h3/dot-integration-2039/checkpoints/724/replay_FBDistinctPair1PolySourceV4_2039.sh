#!/bin/bash
# One corrected lint-only PolySourceV4 module; all three actual predecessors REUSED.
# Root authorization required. Fail closed at first error, no rank evaluation.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
S=$P/distinct-pair1-polysource-v4-source2039
BASE=$R/h3-dot-integration-verified/distinct-pair1-aux-first-2039-v1
AUX=$R/h3-dot-integration-verified/distinct-pair1-aux-v2-2039-v1
FAIL3=$R/h3-dot-integration-verified/distinct-pair1-auxeq-v3-2039-v1
EQ=$R/h3-dot-integration-verified/distinct-pair1-auxeq-v4-2039-v1
FAILPS=$R/h3-dot-integration-verified/distinct-pair1-polysource-v3-2039-v1
[[ $# -eq 1 && ! -e "$1" && ${H3_DISTINCT_POLYSOURCE_V4_PARENT_APPROVAL:-} == yes ]] || exit 5
W=$1
(cd "$S";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
test "$(sha256sum "$S/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 938655ebc4d41341ab9cf6e2fa5bc3d49b462e65469b53d7ca7fa939498ba0f7
(cd "$BASE";sha256sum -c FBV4DistinctPair1Slots2039.ACCEPTED.sha256 >/dev/null;sha256sum -c FBV4DistinctPair1AuxCoords2039.FAILED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBV4DistinctPair1Slots2039.status.txt;done)
test "$(sha256sum "$BASE/FBV4DistinctPair1Slots2039.olean"|cut -d' ' -f1)" = 44347d5485557b49a146e2d07a3d1b9c0fe4483993a9f96e5b4f3581bd141a24
test "$(sha256sum "$BASE/FBV4DistinctPair1Slots2039.ACCEPTED.sha256"|cut -d' ' -f1)" = 0cb0845d8a9305c6d49be3da63e0b0aea3a30d42bb683ec722fd0f1b75294c3a
test "$(sha256sum "$BASE/FBV4DistinctPair1AuxCoords2039.FAILED.sha256"|cut -d' ' -f1)" = d15587cb14a45d6ace15b4d4f59c71fea832810cd076c0d3162442421a0f195c
(cd "$AUX";sha256sum -c FBV4DistinctPair1AuxCoordsV2_2039.ACCEPTED.sha256 >/dev/null;sha256sum -c FBV4DistinctPair1AuxEquationsV2_2039.FAILED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBV4DistinctPair1AuxCoordsV2_2039.status.txt;done)
test "$(sha256sum "$AUX/FBV4DistinctPair1AuxCoordsV2_2039.olean"|cut -d' ' -f1)" = c7b889e22ab9b0538b43ef8424dd9b9998d68a13f661cfae5b4f261f33d18072
test "$(sha256sum "$AUX/FBV4DistinctPair1AuxCoordsV2_2039.ACCEPTED.sha256"|cut -d' ' -f1)" = f35e5d15be0e4a8839e085ab1db24b86d7e4c55d5a9cfeccb1c94878bbfd8099
test "$(sha256sum "$AUX/FBV4DistinctPair1AuxEquationsV2_2039.FAILED.sha256"|cut -d' ' -f1)" = d949b28a6fd2de9eb42124cc902700cd99043affb5b9d055243b23e6eaa73cbd
(cd "$FAIL3";sha256sum -c FBV4DistinctPair1AuxEquationsV3_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAIL3/FBV4DistinctPair1AuxEquationsV3_2039.FAILED.sha256"|cut -d' ' -f1)" = e4d23e688868b0297b06dc30ee849d6389f0c170b14a9596d04545709d138566
(cd "$EQ";sha256sum -c DISTINCT-AUXEQ-V4-ACCEPTED.sha256 >/dev/null;sha256sum -c FBV4DistinctPair1AuxEquationsV4_2039.ACCEPTED.sha256 >/dev/null
for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FBV4DistinctPair1AuxEquationsV4_2039.status.txt;done)
test "$(sha256sum "$EQ/FBV4DistinctPair1AuxEquationsV4_2039.olean"|cut -d' ' -f1)" = 125e3574ebd040c20d5e6347866b8514c2c4a91cc974a508683a6ca5886196d4
test "$(sha256sum "$EQ/FBV4DistinctPair1AuxEquationsV4_2039.ACCEPTED.sha256"|cut -d' ' -f1)" = f56880e38993ea12ca848424e3a830f3cea61fc282697381e73594780373b70f
test "$(sha256sum "$EQ/DISTINCT-AUXEQ-V4-ACCEPTED.sha256"|cut -d' ' -f1)" = c5007ae3372c870e0d4e4c2db3410e47677883486a845bc16862a40c224b84d1
test "$(sha256sum "$S/FBV4DistinctPair1PolySourceV4_2039.lean"|cut -d' ' -f1)" = f256d54dacfbb08572f9539dd495e3672b2bc407318e9d3f9850dda332e384cc
test "$(sha256sum "$EQ/FBV4DistinctPair1PolySourceV3_2039.lean"|cut -d' ' -f1)" = e7479f3f7c233e37fb6c7d3d438f20e3b57225cd4da5e727cf7d6e42feec5533
test "$(sha256sum "$S/FBV4DistinctPair1PolySourceV4_2039Type.lean"|cut -d' ' -f1)" = 2f3c45bd20476ef57a211116eaef94097ca9e41ceee39d2cb599afc7c66abab3
(cd "$FAILPS";sha256sum -c FBV4DistinctPair1PolySourceV3_2039.FAILED.sha256 >/dev/null)
test "$(sha256sum "$FAILPS/FBV4DistinctPair1PolySourceV3_2039.FAILED.sha256"|cut -d' ' -f1)" = e5e13ed4d5683813f7e329b9197b6b96eba07c047d3a3c73e9739e6e0e4d594b
MATH=$R/h3-dot-base-recovery/base/old/math-full
test "$(sha256sum "$MATH/Mathlib/Algebra/MvPolynomial/Funext.olean"|cut -d' ' -f1)" = b919fb91ae1e2e360ed3269026e82bbafecf20b3864660813d89ba87eb8e5c11
test "$(sha256sum "$MATH/Mathlib/Data/Complex/Basic.olean"|cut -d' ' -f1)" = 69be9817d4b73030a99d7fbbb29d2ea213ed5a40a838def6594639d24c882462
test "$(sha256sum "$MATH/Mathlib/Tactic/LinearCombination.olean"|cut -d' ' -f1)" = 1d86ffa954ebec9523134d235223fb004c4b7a220ee1f13aac76bedbe986f74f
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
avail=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 5767168 && $avail -ge 1717986919 ]] || { echo "Resource gate mem=$mem disk=$avail";exit 5; }
cap=3350
limit=1
mkdir "$W";W=$(cd "$W" && pwd)
mods=(FBV4DistinctPair1PolySourceV4_2039)
counts=(6)
for n in "${mods[@]}";do cp "$S/$n.lean" "$S/${n}Type.lean" "$W/";done
cp "$S/SOURCE-MANIFEST.sha256" "$W/"
printf 'mem_available_kib=%s\nlean_cap_mib=%s\ndisk_available_bytes=%s\nmax_modules=%s\nprevious_slots_replayed=0\nprevious_auxcoords_replayed=0\nprevious_auxequations_replayed=0\nphysical_rank_test=none\n' "$mem" "$cap" "$avail" "$limit" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$EQ:$AUX:$BASE:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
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
sha256sum *.ACCEPTED.sha256 resource-gate.txt SOURCE-MANIFEST.sha256 > DISTINCT-POLYSOURCE-V4-ACCEPTED.sha256
